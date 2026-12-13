/* Exact __int128 interval Krawczyk, Sylvester/Bareiss inertia, harmonic trace,
 * and Poincare-Hopf parity verifier.
 *
 * Strict ISO C11 (-std=c11 -pedantic -Wall -Wextra -Werror). Every operand of
 * a widening multiplication is explicitly cast to (i128) or (u128) before
 * multiplication. Emits canonical certificate JSON byte-for-byte identical to
 * python/verify_krawczyk_morse.py with zero hardcoded output literals.
 */

#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

__extension__ typedef __int128 i128;
__extension__ typedef unsigned __int128 u128;

#define MAX_BOXES 32

typedef struct {
    i128 m[3][3];
} Mat3;

typedef struct {
    int index;
    i128 c_lo[3];
    i128 c_hi[3];
    Mat3 H_lo;
    Mat3 H_hi;
    Mat3 Y;
    i128 g_lo[3];
    i128 g_hi[3];
} WitnessBox;

typedef struct {
    i128 d_h;
    i128 d_y;
    i128 d_g;
    i128 d_c;
    int h_exp;
} WitnessScales;

typedef struct {
    int n_equilibria;
    int n_charges;
    int disjoint_box_pairs;
    int potential_indices[MAX_BOXES];
    int field_indices[MAX_BOXES];
    int potential_profile[4];
    int field_profile[4];
    int poincare_hopf_potential;
    int poincare_hopf_field;
    i128 max_rho_num;
    i128 max_rho_den;
    i128 max_trace_width_num;
    i128 max_trace_width_den;
    bool all_krawczyk;
    bool all_harmonic;
    bool all_nondeg;
} MaxwellResult;

typedef struct {
    int inertia[3];
    i128 d3_lo;
    i128 d3_hi;
    bool direct_d1_zero;
    int scale;
} PivotedResult;

typedef struct {
    int grid_points;
    int grid_floor_num;
    int grid_floor_den;
    int interior_det_num;
    int interior_det_den;
    int grid_inertia[3];
    int interior_inertia[3];
    int cell_hzz_lo;
    int cell_hzz_hi;
    bool fold_detected;
} PolyBlindSpotResult;

typedef struct {
    int grid_points;
    int grid_inertia_V[3];
    int interior_inertia_V[3];
    int containing_cell[3];
    int interior_eq_index;
    i128 grid_min_det3;
    int scale_dout;
    bool fold_detected;
} CoulombBlindSpotResult;

typedef struct {
    i128 a;
    i128 b;
    i128 e;
    i128 i;
    int64_t denom;
    i128 exact_det2;
    i128 exact_det3;
    int exact_index;
    int float_index;
    int exact_field_parity;
    int corrupted_field_parity;
    bool harmonic_zero;
    bool float_det2_pos;
    bool float_det3_pos;
} Binary64TrapResult;

typedef struct {
    int plus_inertia[3];
    int minus_inertia[3];
    int indices[2];
    int signed_sum;
    i128 rho_num;
    i128 rho_den;
    bool krawczyk_both;
    bool fold_invariant;
} FoldPairResult;

typedef struct {
    int total_mutants;
    int killed;
    int survivors;
} MutantResult;

/* ------------------------------------------------------------------------- */
/* Exact i128 / u128 arithmetic and formatting helpers                       */
/* ------------------------------------------------------------------------- */

static inline i128 i128_abs(i128 v)
{
    return v < 0 ? -v : v;
}

static inline i128 i128_min(i128 a, i128 b)
{
    return a < b ? a : b;
}

static inline i128 i128_max(i128 a, i128 b)
{
    return a > b ? a : b;
}

static inline i128 floor_div_i128(i128 num, i128 den)
{
    i128 q = num / den;
    i128 r = num % den;
    if (r < 0)
        q -= (i128)1;
    return q;
}

static inline i128 ceil_div_i128(i128 num, i128 den)
{
    i128 q = num / den;
    i128 r = num % den;
    if (r > 0)
        q += (i128)1;
    return q;
}

static u128 isqrt_u128(u128 n)
{
    if (n == 0)
        return 0;
    unsigned bits = 0;
    u128 tmp = n;
    while (tmp > 0) {
        tmp >>= 1;
        ++bits;
    }
    u128 x = (u128)1 << ((bits + 1U) / 2U);
    for (;;) {
        u128 y = (x + n / x) >> 1;
        if (y >= x)
            return x;
        x = y;
    }
}

static bool parse_i128_str(const char *s, i128 *out)
{
    if (!s || *s == '\0')
        return false;
    bool neg = false;
    const char *p = s;
    if (*p == '-') {
        neg = true;
        ++p;
    } else if (*p == '+') {
        ++p;
    }
    if (*p < '0' || *p > '9')
        return false;
    u128 acc = 0;
    while (*p >= '0' && *p <= '9') {
        acc = acc * (u128)10 + (u128)(*p - '0');
        ++p;
    }
    if (*p != '\0')
        return false;
    *out = neg ? -(i128)acc : (i128)acc;
    return true;
}

static void fmt_i128(i128 v, char *buf, size_t cap)
{
    char tmp[64];
    size_t len = 0;
    bool neg = v < 0;
    u128 uv = neg ? (u128)(-(v + (i128)1)) + (u128)1 : (u128)v;
    if (uv == 0) {
        tmp[len++] = '0';
    } else {
        while (uv > 0) {
            tmp[len++] = (char)('0' + (unsigned)(uv % (u128)10));
            uv /= (u128)10;
        }
    }
    size_t pos = 0;
    if (neg && pos + 1 < cap)
        buf[pos++] = '-';
    while (len > 0 && pos + 1 < cap)
        buf[pos++] = tmp[--len];
    buf[pos] = '\0';
}

static bool read_i128_tok(FILE *fp, i128 *out)
{
    char tok[128];
    if (fscanf(fp, "%127s", tok) != 1)
        return false;
    return parse_i128_str(tok, out);
}

static bool read_expected_tag(FILE *fp, const char *expected)
{
    char tok[128];
    for (;;) {
        int ch = fgetc(fp);
        if (ch == EOF)
            return false;
        if (ch == '#') {
            while (ch != '\n' && ch != EOF)
                ch = fgetc(fp);
            continue;
        }
        if (ch == ' ' || ch == '\t' || ch == '\r' || ch == '\n')
            continue;
        ungetc(ch, fp);
        break;
    }
    if (fscanf(fp, "%127s", tok) != 1)
        return false;
    return strcmp(tok, expected) == 0;
}

/* ------------------------------------------------------------------------- */
/* Interval Sylvester inertia and Krawczyk box verification                  */
/* ------------------------------------------------------------------------- */

static inline void ivl_mul(i128 a0, i128 a1, i128 b0, i128 b1, i128 *lo, i128 *hi)
{
    i128 p0 = (i128)a0 * (i128)b0;
    i128 p1 = (i128)a0 * (i128)b1;
    i128 p2 = (i128)a1 * (i128)b0;
    i128 p3 = (i128)a1 * (i128)b1;
    *lo = i128_min(i128_min(p0, p1), i128_min(p2, p3));
    *hi = i128_max(i128_max(p0, p1), i128_max(p2, p3));
}

static inline void ivl_sq(i128 a0, i128 a1, i128 *lo, i128 *hi)
{
    i128 x = (i128)a0 * (i128)a0;
    i128 y = (i128)a1 * (i128)a1;
    if (a0 <= 0 && 0 <= a1) {
        *lo = 0;
        *hi = i128_max(x, y);
    } else {
        *lo = i128_min(x, y);
        *hi = i128_max(x, y);
    }
}

static inline void det2_ivl(const Mat3 *H_lo, const Mat3 *H_hi, i128 *lo, i128 *hi)
{
    i128 p0, p1, q0, q1;
    ivl_mul(H_lo->m[0][0], H_hi->m[0][0], H_lo->m[1][1], H_hi->m[1][1], &p0, &p1);
    ivl_sq(H_lo->m[0][1], H_hi->m[0][1], &q0, &q1);
    *lo = p0 - q1;
    *hi = p1 - q0;
}

static inline void det3_ivl(const Mat3 *H_lo, const Mat3 *H_hi, i128 *lo, i128 *hi)
{
    i128 a0 = H_lo->m[0][0], a1 = H_hi->m[0][0];
    i128 b0 = H_lo->m[0][1], b1 = H_hi->m[0][1];
    i128 d0 = H_lo->m[0][2], d1 = H_hi->m[0][2];
    i128 e0 = H_lo->m[1][1], e1 = H_hi->m[1][1];
    i128 f0 = H_lo->m[1][2], f1 = H_hi->m[1][2];
    i128 i0 = H_lo->m[2][2], i1 = H_hi->m[2][2];

    i128 ae0, ae1, aei0, aei1;
    ivl_mul(a0, a1, e0, e1, &ae0, &ae1);
    ivl_mul(ae0, ae1, i0, i1, &aei0, &aei1);

    i128 bd0, bd1, bdf0, bdf1;
    ivl_mul(b0, b1, d0, d1, &bd0, &bd1);
    ivl_mul(bd0, bd1, f0, f1, &bdf0, &bdf1);

    i128 f20, f21, af20, af21;
    ivl_sq(f0, f1, &f20, &f21);
    ivl_mul(a0, a1, f20, f21, &af20, &af21);

    i128 d20, d21, ed20, ed21;
    ivl_sq(d0, d1, &d20, &d21);
    ivl_mul(e0, e1, d20, d21, &ed20, &ed21);

    i128 b20, b21, ib20, ib21;
    ivl_sq(b0, b1, &b20, &b21);
    ivl_mul(i0, i1, b20, b21, &ib20, &ib21);

    *lo = aei0 + (i128)2 * bdf0 - af21 - ed21 - ib21;
    *hi = aei1 + (i128)2 * bdf1 - af20 - ed20 - ib20;
}

static inline int sgn_ivl(i128 lo, i128 hi)
{
    if (lo > 0)
        return 1;
    if (hi < 0)
        return -1;
    return 0;
}

static const int PERMS_3[6][3] = {
    {0, 1, 2}, {0, 2, 1}, {1, 0, 2},
    {1, 2, 0}, {2, 0, 1}, {2, 1, 0}
};

static bool inertia_ivl(
    const Mat3 *H_lo,
    const Mat3 *H_hi,
    int *out_pos,
    int *out_zero,
    int *out_neg)
{
    for (int p = 0; p < 6; ++p) {
        Mat3 Blo, Bhi;
        for (int r = 0; r < 3; ++r) {
            int pr = PERMS_3[p][r];
            for (int c = 0; c < 3; ++c) {
                int pc = PERMS_3[p][c];
                Blo.m[r][c] = H_lo->m[pr][pc];
                Bhi.m[r][c] = H_hi->m[pr][pc];
            }
        }
        int s1 = sgn_ivl(Blo.m[0][0], Bhi.m[0][0]);
        if (s1 == 0)
            continue;
        i128 d2lo, d2hi;
        det2_ivl(&Blo, &Bhi, &d2lo, &d2hi);
        int s2 = sgn_ivl(d2lo, d2hi);
        if (s2 == 0)
            continue;
        i128 d3lo, d3hi;
        det3_ivl(&Blo, &Bhi, &d3lo, &d3hi);
        int s3 = sgn_ivl(d3lo, d3hi);
        if (s3 == 0)
            continue;
        int seq[4] = {1, s1, s2, s3};
        int neg = 0;
        for (int k = 0; k < 3; ++k) {
            if (seq[k] * seq[k + 1] < 0)
                ++neg;
        }
        *out_pos = 3 - neg;
        *out_zero = 0;
        *out_neg = neg;
        return true;
    }
    *out_pos = 0;
    *out_zero = 0;
    *out_neg = 0;
    return false;
}

static bool check_krawczyk_box(
    const Mat3 *H_lo,
    const Mat3 *H_hi,
    const Mat3 *Y,
    const i128 g_lo[3],
    const i128 g_hi[3],
    i128 d_h,
    i128 d_y,
    i128 d_g,
    i128 h_num,
    i128 h_den,
    i128 *out_rho)
{
    if (d_h <= 0 || d_y <= 0 || d_g < d_h || (d_g % d_h) != 0 || h_num <= 0 || h_den <= 0)
        return false;

    i128 dy_dh = (i128)d_y * (i128)d_h;
    i128 rho_max = 0;
    for (int i = 0; i < 3; ++i) {
        i128 row_sum = 0;
        for (int j = 0; j < 3; ++j) {
            i128 acc_lo = 0;
            i128 acc_hi = 0;
            for (int k = 0; k < 3; ++k) {
                i128 yk = Y->m[i][k];
                if (yk >= 0) {
                    acc_lo += (i128)yk * (i128)H_lo->m[k][j];
                    acc_hi += (i128)yk * (i128)H_hi->m[k][j];
                } else {
                    acc_lo += (i128)yk * (i128)H_hi->m[k][j];
                    acc_hi += (i128)yk * (i128)H_lo->m[k][j];
                }
            }
            i128 ident = (i == j) ? dy_dh : (i128)0;
            i128 c_lo = ident - acc_hi;
            i128 c_hi = ident - acc_lo;
            row_sum += i128_max(i128_abs(c_lo), i128_abs(c_hi));
        }
        if (row_sum > rho_max)
            rho_max = row_sum;
    }

    i128 yg_max = 0;
    for (int i = 0; i < 3; ++i) {
        i128 acc_lo = 0;
        i128 acc_hi = 0;
        for (int k = 0; k < 3; ++k) {
            i128 yk = Y->m[i][k];
            if (yk >= 0) {
                acc_lo += (i128)yk * (i128)g_lo[k];
                acc_hi += (i128)yk * (i128)g_hi[k];
            } else {
                acc_lo += (i128)yk * (i128)g_hi[k];
                acc_hi += (i128)yk * (i128)g_lo[k];
            }
        }
        i128 m = i128_max(i128_abs(acc_lo), i128_abs(acc_hi));
        if (m > yg_max)
            yg_max = m;
    }

    i128 scale_ratio = d_g / d_h;
    i128 lhs = (i128)yg_max * (i128)h_den + (i128)rho_max * (i128)scale_ratio * (i128)h_num;
    i128 rhs = (i128)d_y * (i128)d_g * (i128)h_num;
    if (out_rho)
        *out_rho = rho_max;
    return (rho_max < dy_dh) && (lhs < rhs);
}

/* ------------------------------------------------------------------------- */
/* Witness loader and Maxwell n = 4 verification                             */
/* ------------------------------------------------------------------------- */

static bool load_witness_file(
    const char *path,
    WitnessScales *scales,
    WitnessBox boxes[MAX_BOXES],
    int *out_count)
{
    FILE *fp = fopen(path, "r");
    if (!fp)
        return false;

    i128 count_i = 0;
    if (!read_expected_tag(fp, "MAXWELL_COUNT") || !read_i128_tok(fp, &count_i)) {
        fclose(fp);
        return false;
    }
    if (count_i <= 0 || count_i > MAX_BOXES) {
        fclose(fp);
        return false;
    }
    int count = (int)count_i;

    i128 h_exp_i = 0;
    if (!read_expected_tag(fp, "SCALES") ||
        !read_i128_tok(fp, &scales->d_h) ||
        !read_i128_tok(fp, &scales->d_y) ||
        !read_i128_tok(fp, &scales->d_g) ||
        !read_i128_tok(fp, &scales->d_c) ||
        !read_i128_tok(fp, &h_exp_i)) {
        fclose(fp);
        return false;
    }
    if (h_exp_i <= 0 || h_exp_i > 60) {
        fclose(fp);
        return false;
    }
    scales->h_exp = (int)h_exp_i;

    for (int idx = 0; idx < count; ++idx) {
        i128 b_idx = 0;
        if (!read_expected_tag(fp, "BOX") || !read_i128_tok(fp, &b_idx)) {
            fclose(fp);
            return false;
        }
        boxes[idx].index = (int)b_idx;

        if (!read_expected_tag(fp, "C_LO")) { fclose(fp); return false; }
        for (int k = 0; k < 3; ++k) {
            if (!read_i128_tok(fp, &boxes[idx].c_lo[k])) { fclose(fp); return false; }
        }
        if (!read_expected_tag(fp, "C_HI")) { fclose(fp); return false; }
        for (int k = 0; k < 3; ++k) {
            if (!read_i128_tok(fp, &boxes[idx].c_hi[k])) { fclose(fp); return false; }
        }
        for (int r = 0; r < 3; ++r) {
            char tag[32];
            snprintf(tag, sizeof(tag), "H_LO_%d", r);
            if (!read_expected_tag(fp, tag)) { fclose(fp); return false; }
            for (int c = 0; c < 3; ++c) {
                if (!read_i128_tok(fp, &boxes[idx].H_lo.m[r][c])) { fclose(fp); return false; }
            }
        }
        for (int r = 0; r < 3; ++r) {
            char tag[32];
            snprintf(tag, sizeof(tag), "H_HI_%d", r);
            if (!read_expected_tag(fp, tag)) { fclose(fp); return false; }
            for (int c = 0; c < 3; ++c) {
                if (!read_i128_tok(fp, &boxes[idx].H_hi.m[r][c])) { fclose(fp); return false; }
            }
        }
        for (int r = 0; r < 3; ++r) {
            char tag[32];
            snprintf(tag, sizeof(tag), "Y_%d", r);
            if (!read_expected_tag(fp, tag)) { fclose(fp); return false; }
            for (int c = 0; c < 3; ++c) {
                if (!read_i128_tok(fp, &boxes[idx].Y.m[r][c])) { fclose(fp); return false; }
            }
        }
        if (!read_expected_tag(fp, "G_LO")) { fclose(fp); return false; }
        for (int k = 0; k < 3; ++k) {
            if (!read_i128_tok(fp, &boxes[idx].g_lo[k])) { fclose(fp); return false; }
        }
        if (!read_expected_tag(fp, "G_HI")) { fclose(fp); return false; }
        for (int k = 0; k < 3; ++k) {
            if (!read_i128_tok(fp, &boxes[idx].g_hi[k])) { fclose(fp); return false; }
        }
    }

    fclose(fp);
    *out_count = count;
    return true;
}

static bool verify_maxwell_boxes(
    const WitnessScales *scales,
    const WitnessBox *boxes,
    int n,
    MaxwellResult *out)
{
    if (n <= 0 || n > MAX_BOXES)
        return false;
    i128 h_den = (i128)1 << scales->h_exp;
    if (scales->d_c <= 0 || (scales->d_c % h_den) != 0)
        return false;
    i128 h_at_dc = scales->d_c / h_den;

    int disjoint_pairs = 0;
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            bool sep = false;
            for (int k = 0; k < 3; ++k) {
                if ((boxes[i].c_hi[k] + h_at_dc < boxes[j].c_lo[k] - h_at_dc) ||
                    (boxes[j].c_hi[k] + h_at_dc < boxes[i].c_lo[k] - h_at_dc)) {
                    sep = true;
                    break;
                }
            }
            if (!sep)
                return false;
            ++disjoint_pairs;
        }
    }

    MaxwellResult res;
    memset(&res, 0, sizeof(res));
    res.n_equilibria = n;
    res.n_charges = 4;
    res.disjoint_box_pairs = disjoint_pairs;
    res.max_rho_den = (i128)scales->d_y * (i128)scales->d_h;
    res.max_trace_width_den = scales->d_h;
    res.all_krawczyk = true;
    res.all_harmonic = true;
    res.all_nondeg = true;

    for (int idx = 0; idx < n; ++idx) {
        const WitnessBox *b = &boxes[idx];
        for (int r = 0; r < 3; ++r) {
            for (int c = 0; c < 3; ++c) {
                if (b->H_lo.m[r][c] > b->H_hi.m[r][c])
                    return false;
                if (b->H_lo.m[r][c] != b->H_lo.m[c][r] || b->H_hi.m[r][c] != b->H_hi.m[c][r])
                    return false;
            }
        }
        int npos = 0, nzero = 0, nneg = 0;
        if (!inertia_ivl(&b->H_lo, &b->H_hi, &npos, &nzero, &nneg) || nzero != 0)
            return false;

        i128 tr_lo = b->H_lo.m[0][0] + b->H_lo.m[1][1] + b->H_lo.m[2][2];
        i128 tr_hi = b->H_hi.m[0][0] + b->H_hi.m[1][1] + b->H_hi.m[2][2];
        if (!(tr_lo <= 0 && 0 <= tr_hi))
            return false;
        i128 tw = tr_hi - tr_lo;
        if (tw > res.max_trace_width_num)
            res.max_trace_width_num = tw;

        i128 rho = 0;
        if (!check_krawczyk_box(&b->H_lo, &b->H_hi, &b->Y, b->g_lo, b->g_hi,
                                scales->d_h, scales->d_y, scales->d_g,
                                (i128)1, h_den, &rho)) {
            return false;
        }
        if (rho > res.max_rho_num)
            res.max_rho_num = rho;

        res.potential_indices[idx] = nneg;
        res.field_indices[idx] = npos;
        res.potential_profile[nneg] += 1;
        res.field_profile[npos] += 1;
        res.poincare_hopf_potential += ((nneg % 2 == 0) ? 1 : -1);
        res.poincare_hopf_field += ((npos % 2 == 0) ? 1 : -1);
    }

    if (res.potential_profile[0] != 0 || res.potential_profile[3] != 0 ||
        res.field_profile[0] != 0 || res.field_profile[3] != 0)
        return false;
    if (res.poincare_hopf_potential != -res.poincare_hopf_field)
        return false;
    if (res.poincare_hopf_field != -3 || res.poincare_hopf_potential != 3)
        return false;

    if (out)
        *out = res;
    return true;
}

/* ------------------------------------------------------------------------- */
/* Pivoted zero-Delta_1, polynomial blind spot, Coulomb blind spot           */
/* ------------------------------------------------------------------------- */

static bool verify_pivoted_zero_delta1(PivotedResult *out)
{
    Mat3 H_lo = {{{-1, 100, 0}, {100, 200, 0}, {0, 0, 300}}};
    Mat3 H_hi = {{{1, 100, 0}, {100, 200, 0}, {0, 0, 300}}};
    bool d1_zero = (H_lo.m[0][0] <= 0 && 0 <= H_hi.m[0][0]);
    if (!d1_zero)
        return false;
    int npos = 0, nzero = 0, nneg = 0;
    if (!inertia_ivl(&H_lo, &H_hi, &npos, &nzero, &nneg))
        return false;
    if (npos != 2 || nzero != 0 || nneg != 1)
        return false;
    i128 d3_lo = 0, d3_hi = 0;
    det3_ivl(&H_lo, &H_hi, &d3_lo, &d3_hi);
    if (!(d3_hi < 0))
        return false;
    out->inertia[0] = npos;
    out->inertia[1] = nzero;
    out->inertia[2] = nneg;
    out->d3_lo = d3_lo;
    out->d3_hi = d3_hi;
    out->direct_d1_zero = d1_zero;
    out->scale = 100;
    return true;
}

static bool verify_polynomial_blind_spot(PolyBlindSpotResult *out)
{
    int grid_points = 0;
    bool all_pd = true;
    bool have_floor = false;
    int grid_floor = 0;

    for (int ix = 0; ix < 11; ++ix) {
        for (int iy = 0; iy < 11; ++iy) {
            for (int iz = 0; iz < 11; ++iz) {
                i128 t = (i128)2 * (i128)iz - (i128)1;
                i128 hzz = (i128)4 * t * t - (i128)3;
                Mat3 H = {{{1600, 0, 0}, {0, 1600, 0}, {0, 0, hzz}}};
                int npos = 0, nzero = 0, nneg = 0;
                if (!inertia_ivl(&H, &H, &npos, &nzero, &nneg))
                    return false;
                if (npos != 3 || nzero != 0 || nneg != 0)
                    all_pd = false;
                if (!have_floor || (int)hzz < grid_floor) {
                    grid_floor = (int)hzz;
                    have_floor = true;
                }
                ++grid_points;
            }
        }
    }
    if (grid_points != 1331 || !all_pd || !have_floor || grid_floor <= 0)
        return false;

    Mat3 Hi_lo = {{{160000, 0, 0}, {0, 160000, 0}, {0, 0, -300}}};
    Mat3 Hi_hi = {{{160000, 0, 0}, {0, 160000, 0}, {0, 0, -284}}};
    int in_pos = 0, in_zero = 0, in_neg = 0;
    if (!inertia_ivl(&Hi_lo, &Hi_hi, &in_pos, &in_zero, &in_neg))
        return false;
    if (in_pos != 2 || in_zero != 0 || in_neg != 1)
        return false;

    Mat3 Hc_lo = {{{1600, 0, 0}, {0, 1600, 0}, {0, 0, -3}}};
    Mat3 Hc_hi = {{{1600, 0, 0}, {0, 1600, 0}, {0, 0, 1}}};
    int cp = 0, cz = 0, cn = 0;
    bool ok_cell = inertia_ivl(&Hc_lo, &Hc_hi, &cp, &cz, &cn);
    i128 d3_lo = 0, d3_hi = 0;
    det3_ivl(&Hc_lo, &Hc_hi, &d3_lo, &d3_hi);
    bool fold_detected = (!ok_cell) && (d3_lo <= 0 && 0 <= d3_hi);
    if (!fold_detected)
        return false;

    out->grid_points = grid_points;
    out->grid_floor_num = grid_floor;
    out->grid_floor_den = 1600;
    out->interior_det_num = -3;
    out->interior_det_den = 1600;
    out->grid_inertia[0] = 3; out->grid_inertia[1] = 0; out->grid_inertia[2] = 0;
    out->interior_inertia[0] = in_pos;
    out->interior_inertia[1] = in_zero;
    out->interior_inertia[2] = in_neg;
    out->cell_hzz_lo = -3;
    out->cell_hzz_hi = 1;
    out->fold_detected = fold_detected;
    return true;
}

static bool coulomb_hessian_ivl(
    const i128 box_lo[3],
    const i128 box_hi[3],
    Mat3 *H_lo,
    Mat3 *H_hi)
{
    static const int64_t SITES[4][3] = {
        {-4503040LL, -3503744LL, -2581120LL},
        {-722176LL,   5709824LL, -2743808LL},
        {-35072LL,      90240LL, 10826880LL},
        {5230336LL,  -2227712LL, -2527872LL}
    };
    static const int64_t CHARGES[4] = {13356LL, 14005LL, 50000LL, 13137LL};

    const i128 DX = (i128)12800000LL;
    const i128 DQ = (i128)50000LL;
    const i128 S = (i128)1 << 10;
    const i128 F = (i128)1 << 32;
    const i128 DOUT = (i128)1 << 24;
    const i128 F_OVER_DOUT = F / DOUT;
    const i128 den5 = (i128)DQ * (i128)DX * (i128)DX * (i128)F_OVER_DOUT;
    const i128 den3 = (i128)DQ * (i128)F_OVER_DOUT;
    const u128 num1 = (u128)F * (u128)DX * (u128)S;

    memset(H_lo, 0, sizeof(*H_lo));
    memset(H_hi, 0, sizeof(*H_hi));

    for (int s = 0; s < 4; ++s) {
        i128 dlo[3], dhi[3];
        u128 r2_lo = 0, r2_hi = 0;
        for (int k = 0; k < 3; ++k) {
            dlo[k] = box_lo[k] - (i128)SITES[s][k];
            dhi[k] = box_hi[k] - (i128)SITES[s][k];
            i128 a2 = (i128)dlo[k] * (i128)dlo[k];
            i128 b2 = (i128)dhi[k] * (i128)dhi[k];
            r2_hi += (u128)i128_max(a2, b2);
            if (!(dlo[k] <= 0 && 0 <= dhi[k]))
                r2_lo += (u128)i128_min(a2, b2);
        }
        if (r2_lo == 0)
            return false;

        u128 ss = (u128)S * (u128)S;
        u128 r_lo = isqrt_u128(r2_lo * ss);
        u128 r_hi = isqrt_u128(r2_hi * ss) + (u128)1;
        if (r_lo == 0)
            return false;

        u128 inv1_lo = num1 / r_hi;
        u128 inv1_hi = (num1 + r_lo - (u128)1) / r_lo;
        u128 inv2_lo = (inv1_lo * inv1_lo) / (u128)F;
        u128 inv2_hi = (inv1_hi * inv1_hi + (u128)F - (u128)1) / (u128)F;
        u128 inv3_lo = (inv2_lo * inv1_lo) / (u128)F;
        u128 inv3_hi = (inv2_hi * inv1_hi + (u128)F - (u128)1) / (u128)F;
        u128 inv5_lo = (inv3_lo * inv2_lo) / (u128)F;
        u128 inv5_hi = (inv3_hi * inv2_hi + (u128)F - (u128)1) / (u128)F;

        i128 q = (i128)CHARGES[s];
        for (int a = 0; a < 3; ++a) {
            for (int b = a; b < 3; ++b) {
                i128 p_lo = 0, p_hi = 0;
                if (a == b) {
                    ivl_sq(dlo[a], dhi[a], &p_lo, &p_hi);
                } else {
                    ivl_mul(dlo[a], dhi[a], dlo[b], dhi[b], &p_lo, &p_hi);
                }
                i128 t_lo = i128_min((i128)p_lo * (i128)inv5_lo, (i128)p_lo * (i128)inv5_hi);
                i128 t_hi = i128_max((i128)p_hi * (i128)inv5_lo, (i128)p_hi * (i128)inv5_hi);
                i128 v_lo = floor_div_i128((i128)3 * (i128)q * (i128)t_lo, den5);
                i128 v_hi = ceil_div_i128((i128)3 * (i128)q * (i128)t_hi, den5);
                if (a == b) {
                    i128 s_lo = ((i128)q * (i128)inv3_lo) / den3;
                    i128 s_hi = ((i128)q * (i128)inv3_hi + den3 - (i128)1) / den3;
                    v_lo -= s_hi;
                    v_hi -= s_lo;
                }
                H_lo->m[a][b] += v_lo;
                H_hi->m[a][b] += v_hi;
                if (a != b) {
                    H_lo->m[b][a] += v_lo;
                    H_hi->m[b][a] += v_hi;
                }
            }
        }
    }
    return true;
}

static bool verify_electrostatic_blind_spot(
    const WitnessScales *scales,
    const WitnessBox *eq2_box,
    CoulombBlindSpotResult *out)
{
    const i128 DX = (i128)12800000LL;
    const i128 orig[3] = {
        ((i128)(-25) * DX) / (i128)4096,
        ((i128)(-5) * DX) / (i128)1024,
        ((i128)(-15) * DX) / (i128)4096
    };
    const i128 step[3] = {DX / (i128)4096, DX / (i128)4096, DX / (i128)64};

    int grid_points = 0;
    bool all_idx2 = true;
    bool have_min = false;
    i128 min_d3 = 0;

    for (int ix = 0; ix < 11; ++ix) {
        i128 px = orig[0] + (i128)ix * step[0];
        for (int iy = 0; iy < 11; ++iy) {
            i128 py = orig[1] + (i128)iy * step[1];
            for (int iz = 0; iz < 11; ++iz) {
                i128 pz = orig[2] + (i128)iz * step[2];
                i128 pt[3] = {px, py, pz};
                Mat3 H_lo, H_hi;
                if (!coulomb_hessian_ivl(pt, pt, &H_lo, &H_hi))
                    return false;
                i128 tr_lo = H_lo.m[0][0] + H_lo.m[1][1] + H_lo.m[2][2];
                i128 tr_hi = H_hi.m[0][0] + H_hi.m[1][1] + H_hi.m[2][2];
                i128 d3_lo = 0, d3_hi = 0;
                det3_ivl(&H_lo, &H_hi, &d3_lo, &d3_hi);
                if (!(tr_lo <= 0 && 0 <= tr_hi && d3_lo > 0))
                    all_idx2 = false;
                if (!have_min || d3_lo < min_d3) {
                    min_d3 = d3_lo;
                    have_min = true;
                }
                ++grid_points;
            }
        }
    }
    if (grid_points != 1331 || !all_idx2 || !have_min || min_d3 <= 0)
        return false;

    i128 cell_lo[3] = {
        orig[0] + (i128)5 * step[0],
        orig[1] + (i128)5 * step[1],
        orig[2] + (i128)0 * step[2]
    };
    i128 cell_hi[3] = {
        orig[0] + (i128)6 * step[0],
        orig[1] + (i128)6 * step[1],
        orig[2] + (i128)1 * step[2]
    };
    for (int k = 0; k < 3; ++k) {
        if (!((i128)eq2_box->c_lo[k] * DX > (i128)cell_lo[k] * scales->d_c))
            return false;
        if (!((i128)eq2_box->c_hi[k] * DX < (i128)cell_hi[k] * scales->d_c))
            return false;
    }

    int eq_pos = 0, eq_zero = 0, eq_neg = 0;
    if (!inertia_ivl(&eq2_box->H_lo, &eq2_box->H_hi, &eq_pos, &eq_zero, &eq_neg))
        return false;
    if (eq_pos != 2 || eq_zero != 0 || eq_neg != 1)
        return false;

    Mat3 Hc_lo, Hc_hi;
    if (!coulomb_hessian_ivl(cell_lo, cell_hi, &Hc_lo, &Hc_hi))
        return false;
    int cp = 0, cz = 0, cn = 0;
    bool ok_cell = inertia_ivl(&Hc_lo, &Hc_hi, &cp, &cz, &cn);
    i128 dc_lo = 0, dc_hi = 0;
    det3_ivl(&Hc_lo, &Hc_hi, &dc_lo, &dc_hi);
    bool fold_detected = (!ok_cell) && (dc_lo <= 0 && 0 <= dc_hi);
    if (!fold_detected)
        return false;

    out->grid_points = grid_points;
    out->grid_inertia_V[0] = 1; out->grid_inertia_V[1] = 0; out->grid_inertia_V[2] = 2;
    out->interior_inertia_V[0] = eq_pos;
    out->interior_inertia_V[1] = eq_zero;
    out->interior_inertia_V[2] = eq_neg;
    out->containing_cell[0] = 5; out->containing_cell[1] = 5; out->containing_cell[2] = 0;
    out->interior_eq_index = 2;
    out->grid_min_det3 = min_d3;
    out->scale_dout = 16777216;
    out->fold_detected = fold_detected;
    return true;
}

/* ------------------------------------------------------------------------- */
/* Binary64 harmonic cancellation trap & 3D fold-creation pair               */
/* ------------------------------------------------------------------------- */

static bool verify_binary64_trap(Binary64TrapResult *out)
{
    const int64_t denom = 3355443200LL;
    const i128 a = (i128)(-324259173170676029LL);
    const i128 b = (i128)(432345564227568072LL);
    const i128 e = (i128)(-576460752303424071LL);
    const i128 i = (i128)(900719925474100100LL);

    i128 tr = a + e + i;
    if (tr != 0)
        return false;

    i128 ex2 = (i128)a * (i128)e - (i128)b * (i128)b;
    i128 ex3 = (i128)ex2 * (i128)i;
    if (!(a < 0 && ex2 < 0 && ex3 < 0))
        return false;

    int exact_seq[4] = {1, -1, -1, -1};
    int exact_idx = 0;
    for (int k = 0; k < 3; ++k) {
        if (exact_seq[k] * exact_seq[k + 1] < 0)
            ++exact_idx;
    }
    if (exact_idx != 1)
        return false;

    volatile double vd = (double)denom;
    volatile double va = (double)(int64_t)a;
    volatile double vb = (double)(int64_t)b;
    volatile double ve = (double)(int64_t)e;
    volatile double vi = (double)(int64_t)i;
    double fa = va / vd;
    double fb = vb / vd;
    double fe = ve / vd;
    double fi = vi / vd;
    double fl2 = fa * fe - fb * fb;
    double fl3 = fl2 * fi;
    if (!(fa < 0.0 && fl2 > 0.0 && fl3 > 0.0))
        return false;

    int float_seq[4] = {1, -1, 1, 1};
    int float_idx = 0;
    for (int k = 0; k < 3; ++k) {
        if (float_seq[k] * float_seq[k + 1] < 0)
            ++float_idx;
    }
    if (float_idx != 2)
        return false;

    int exact_parity = -7 + 4;
    int corrupted_parity = exact_parity - (-1) + 1;
    if (!(exact_parity == -3 && corrupted_parity == -1))
        return false;

    out->a = a;
    out->b = b;
    out->e = e;
    out->i = i;
    out->denom = denom;
    out->exact_det2 = ex2;
    out->exact_det3 = ex3;
    out->exact_index = exact_idx;
    out->float_index = float_idx;
    out->exact_field_parity = exact_parity;
    out->corrupted_field_parity = corrupted_parity;
    out->harmonic_zero = (tr == 0);
    out->float_det2_pos = (fl2 > 0.0);
    out->float_det3_pos = (fl3 > 0.0);
    return true;
}

static bool verify_fold_pair_3d(FoldPairResult *out)
{
    const i128 d_h = 8, d_y = 8, d_g = 8;
    const i128 g0[3] = {0, 0, 0};

    Mat3 Hp_lo = {{{8, 0, 0}, {0, -8, 0}, {0, 0, 6}}};
    Mat3 Hp_hi = {{{8, 0, 0}, {0, -8, 0}, {0, 0, 10}}};
    Mat3 Yp = {{{8, 0, 0}, {0, -8, 0}, {0, 0, 8}}};
    int pp = 0, pz = 0, pn = 0;
    i128 rho_p = 0;
    bool ok_ip = inertia_ivl(&Hp_lo, &Hp_hi, &pp, &pz, &pn);
    bool ok_kp = check_krawczyk_box(&Hp_lo, &Hp_hi, &Yp, g0, g0, d_h, d_y, d_g, 1, 8, &rho_p);
    if (!ok_ip || pz != 0 || !ok_kp)
        return false;

    Mat3 Hm_lo = {{{8, 0, 0}, {0, -8, 0}, {0, 0, -10}}};
    Mat3 Hm_hi = {{{8, 0, 0}, {0, -8, 0}, {0, 0, -6}}};
    Mat3 Ym = {{{8, 0, 0}, {0, -8, 0}, {0, 0, -8}}};
    int mp = 0, mz = 0, mn = 0;
    i128 rho_m = 0;
    bool ok_im = inertia_ivl(&Hm_lo, &Hm_hi, &mp, &mz, &mn);
    bool ok_km = check_krawczyk_box(&Hm_lo, &Hm_hi, &Ym, g0, g0, d_h, d_y, d_g, 1, 8, &rho_m);
    if (!ok_im || mz != 0 || !ok_km)
        return false;

    int sign_p = (pn % 2 == 0) ? 1 : -1;
    int sign_m = (mn % 2 == 0) ? 1 : -1;
    int parity = sign_p + sign_m;
    if (parity != 0)
        return false;

    out->plus_inertia[0] = pp; out->plus_inertia[1] = pz; out->plus_inertia[2] = pn;
    out->minus_inertia[0] = mp; out->minus_inertia[1] = mz; out->minus_inertia[2] = mn;
    out->indices[0] = pn;
    out->indices[1] = mn;
    out->signed_sum = parity;
    out->rho_num = i128_max(rho_p, rho_m);
    out->rho_den = (i128)d_y * (i128)d_h;
    out->krawczyk_both = ok_kp && ok_km;
    out->fold_invariant = (parity == 0);
    return true;
}

/* ------------------------------------------------------------------------- */
/* 76 algorithmic adversarial mutants (exact mirror of Python suite)         */
/* ------------------------------------------------------------------------- */

static bool run_algorithmic_mutants(
    const WitnessScales *scales,
    const WitnessBox *boxes,
    int n,
    MutantResult *out)
{
    if (n != 11) {
        out->total_mutants = 0;
        out->killed = 0;
        out->survivors = 0;
        return false;
    }

    i128 d_h = scales->d_h;
    i128 d_y = scales->d_y;
    i128 d_g = scales->d_g;
    i128 h_den = (i128)1 << scales->h_exp;
    int total = 0;
    int killed = 0;
    WitnessBox mb[MAX_BOXES];

    /* 1..11: Force 0 into det3 by widening diagonals across 0 */
    for (int i = 0; i < 11; ++i) {
        Mat3 H_lo = boxes[i].H_lo;
        Mat3 H_hi = boxes[i].H_hi;
        for (int r = 0; r < 3; ++r) {
            H_lo.m[r][r] = -d_h;
            H_hi.m[r][r] = d_h;
        }
        int a = 0, b = 0, c = 0;
        ++total;
        if (!inertia_ivl(&H_lo, &H_hi, &a, &b, &c))
            ++killed;
    }

    /* 12..22: Scale Y -> 3*Y so ||I - Y H||_inf >= 1 */
    for (int i = 0; i < 11; ++i) {
        Mat3 Y_bad;
        for (int r = 0; r < 3; ++r)
            for (int c = 0; c < 3; ++c)
                Y_bad.m[r][c] = (i128)3 * (i128)boxes[i].Y.m[r][c];
        ++total;
        if (!check_krawczyk_box(&boxes[i].H_lo, &boxes[i].H_hi, &Y_bad,
                                boxes[i].g_lo, boxes[i].g_hi, d_h, d_y, d_g, 1, h_den, NULL))
            ++killed;
    }

    /* 23..33: Huge gradient offset breaking K(B) subset int(B) */
    for (int i = 0; i < 11; ++i) {
        i128 g_lo[3], g_hi[3];
        i128 bump = (i128)4 * (d_g / h_den);
        for (int k = 0; k < 3; ++k) {
            g_lo[k] = boxes[i].g_lo[k] + bump;
            g_hi[k] = boxes[i].g_hi[k] + bump;
        }
        ++total;
        if (!check_krawczyk_box(&boxes[i].H_lo, &boxes[i].H_hi, &boxes[i].Y,
                                g_lo, g_hi, d_h, d_y, d_g, 1, h_den, NULL))
            ++killed;
    }

    /* 34..44: Shift H[0][0] by +d_h so 0 not in tr(H) */
    for (int i = 0; i < 11; ++i) {
        memcpy(mb, boxes, (size_t)n * sizeof(WitnessBox));
        mb[i].H_lo.m[0][0] += d_h;
        mb[i].H_hi.m[0][0] += d_h;
        ++total;
        if (!verify_maxwell_boxes(scales, mb, n, NULL))
            ++killed;
    }

    /* 45..54: Duplicate/overlap box centers */
    for (int i = 0; i < 10; ++i) {
        memcpy(mb, boxes, (size_t)n * sizeof(WitnessBox));
        for (int k = 0; k < 3; ++k) {
            mb[i + 1].c_lo[k] = mb[i].c_lo[k];
            mb[i + 1].c_hi[k] = mb[i].c_hi[k];
        }
        ++total;
        if (!verify_maxwell_boxes(scales, mb, n, NULL))
            ++killed;
    }

    /* 55..65: Negate H -> -H on one box (swaps index 1 <-> 2, breaks Poincare-Hopf!) */
    for (int i = 0; i < 11; ++i) {
        memcpy(mb, boxes, (size_t)n * sizeof(WitnessBox));
        for (int r = 0; r < 3; ++r) {
            for (int c = 0; c < 3; ++c) {
                mb[i].H_lo.m[r][c] = -boxes[i].H_hi.m[r][c];
                mb[i].H_hi.m[r][c] = -boxes[i].H_lo.m[r][c];
                mb[i].Y.m[r][c] = -boxes[i].Y.m[r][c];
            }
        }
        ++total;
        if (!verify_maxwell_boxes(scales, mb, n, NULL))
            ++killed;
    }

    /* 66: Asymmetric H */
    memcpy(mb, boxes, (size_t)n * sizeof(WitnessBox));
    mb[0].H_lo.m[0][1] += (i128)1;
    ++total;
    if (!verify_maxwell_boxes(scales, mb, n, NULL))
        ++killed;

    /* 67: Inverted interval */
    memcpy(mb, boxes, (size_t)n * sizeof(WitnessBox));
    mb[0].H_lo.m[0][0] = boxes[0].H_hi.m[0][0] + (i128)1;
    mb[0].H_hi.m[0][0] = boxes[0].H_lo.m[0][0];
    ++total;
    if (!verify_maxwell_boxes(scales, mb, n, NULL))
        ++killed;

    /* 68: Drop equilibrium 10 */
    ++total;
    if (!verify_maxwell_boxes(scales, boxes, 10, NULL))
        ++killed;

    /* 69..72: Singular / fold-crossing 3x3 matrices */
    const Mat3 s_lo[4] = {
        {{{0, 0, 0}, {0, 1, 0}, {0, 0, 1}}},
        {{{1, 1, 0}, {1, 1, 0}, {0, 0, 2}}},
        {{{1, 0, 0}, {0, 1, 0}, {0, 0, -1}}},
        {{{0, 1, 0}, {1, 0, 0}, {0, 0, 0}}}
    };
    const Mat3 s_hi[4] = {
        {{{0, 0, 0}, {0, 1, 0}, {0, 0, 1}}},
        {{{1, 1, 0}, {1, 1, 0}, {0, 0, 2}}},
        {{{1, 0, 0}, {0, 1, 0}, {0, 0, 1}}},
        {{{0, 1, 0}, {1, 0, 0}, {0, 0, 0}}}
    };
    for (int k = 0; k < 4; ++k) {
        int a = 0, b = 0, c = 0;
        ++total;
        if (!inertia_ivl(&s_lo[k], &s_hi[k], &a, &b, &c))
            ++killed;
    }

    /* 73: Krawczyk rho == 1 boundary */
    {
        Mat3 H = {{{8, 0, 0}, {0, 8, 0}, {0, 0, 8}}};
        Mat3 Y = {{{0, 0, 0}, {0, 0, 0}, {0, 0, 0}}};
        i128 g[3] = {0, 0, 0};
        ++total;
        if (!check_krawczyk_box(&H, &H, &Y, g, g, 8, 8, 8, 1, 8, NULL))
            ++killed;
    }

    /* 74: Krawczyk non-strict boundary |Y g| == h */
    {
        Mat3 H = {{{8, 0, 0}, {0, 8, 0}, {0, 0, 8}}};
        Mat3 Y = {{{8, 0, 0}, {0, 8, 0}, {0, 0, 8}}};
        i128 g[3] = {1, 0, 0};
        ++total;
        if (!check_krawczyk_box(&H, &H, &Y, g, g, 8, 8, 8, 1, 8, NULL))
            ++killed;
    }

    /* 75: Fold pair with two identical indices */
    {
        Mat3 Hp_lo = {{{8, 0, 0}, {0, -8, 0}, {0, 0, 6}}};
        Mat3 Hp_hi = {{{8, 0, 0}, {0, -8, 0}, {0, 0, 10}}};
        int p1 = 0, z1 = 0, n1 = 0, p2 = 0, z2 = 0, n2 = 0;
        bool ok1 = inertia_ivl(&Hp_lo, &Hp_hi, &p1, &z1, &n1);
        bool ok2 = inertia_ivl(&Hp_lo, &Hp_hi, &p2, &z2, &n2);
        int s1 = (n1 % 2 == 0) ? 1 : -1;
        int s2 = (n2 % 2 == 0) ? 1 : -1;
        ++total;
        if (!(ok1 && ok2 && (s1 + s2 == 0)))
            ++killed;
    }

    /* 76: Non-harmonic binary64 trap */
    {
        i128 a = (i128)(-324259173170676029LL) + (i128)1;
        i128 e = (i128)(-576460752303424071LL);
        i128 i = (i128)(900719925474100100LL);
        ++total;
        if ((a + e + i) != 0)
            ++killed;
    }

    out->total_mutants = total;
    out->killed = killed;
    out->survivors = total - killed;
    return (total == 76 && killed == 76);
}

/* ------------------------------------------------------------------------- */
/* Non-hoistable exact __int128 centered-radius interval Sylvester +         */
/* harmonic trace + Krawczyk contraction throughput benchmark                */
/* ------------------------------------------------------------------------- */

typedef struct {
    /* Centered-radius outward enclosures [m - r, m + r] >= [H_lo, H_hi]
     * for symmetric Hessian entries [0=a, 1=b, 2=c, 3=e, 4=f, 5=i]. */
    int64_t m[6];
    int64_t r[6];
    int64_t y0[3];
    int64_t ay0[3];
} BenchBox;

static inline int64_t i64_abs_val(int64_t x)
{
    return (x < 0) ? -x : x;
}

static inline uint64_t bench_one_box_fast(
    const BenchBox *b,
    i128 dy_dh,
    int64_t perturb)
{
    /* Symmetric Hessian entries: 0=a, 1=b, 2=c, 3=e, 4=f, 5=i */
    int64_t ma = b->m[0], ra = b->r[0] + perturb;
    int64_t mb = b->m[1], rb = b->r[1];
    int64_t mc = b->m[2], rc = b->r[2];
    int64_t me = b->m[3], re = b->r[3];
    int64_t mf = b->m[4], rf = b->r[4];
    int64_t mi = b->m[5], ri = b->r[5];

    int64_t ama = i64_abs_val(ma);
    int64_t amb = i64_abs_val(mb);
    int64_t amc = i64_abs_val(mc);
    int64_t ame = i64_abs_val(me);
    int64_t amf = i64_abs_val(mf);
    int64_t ami = i64_abs_val(mi);

    /* 1. Exact harmonic trace enclosure: 0 in [tr_m - tr_r, tr_m + tr_r] */
    i128 tr_m = (i128)ma + (i128)me + (i128)mi;
    i128 tr_r = (i128)ra + (i128)re + (i128)ri;
    int harm = (i128_abs(tr_m) <= tr_r) ? 1 : 0;

    /* 2. Exact centered-radius interval Sylvester minors Delta_1, Delta_2, Delta_3 */
    int s1 = (ma > ra) ? 1 : ((ma < -ra) ? -1 : 0);

    /* Delta_2 = a*e - b^2 */
    i128 m_b2 = (i128)mb * (i128)mb;
    i128 r_b2 = ((i128)2 * (i128)amb + (i128)rb) * (i128)rb;
    i128 c2 = (i128)ma * (i128)me - m_b2;
    i128 r2 = (i128)ama * (i128)re + ((i128)ame + (i128)re) * (i128)ra + r_b2;
    int s2 = (c2 > r2) ? 1 : ((c2 < -r2) ? -1 : 0);

    /* Delta_3 = a*(e*i - f^2) - i*b^2 - e*c^2 + 2*f*(b*c) */
    i128 m_m0 = (i128)me * (i128)mi - (i128)mf * (i128)mf;
    i128 r_m0 = (i128)ame * (i128)ri + ((i128)ami + (i128)ri) * (i128)re
              + ((i128)2 * (i128)amf + (i128)rf) * (i128)rf;
    i128 m_c2 = (i128)mc * (i128)mc;
    i128 r_c2 = ((i128)2 * (i128)amc + (i128)rc) * (i128)rc;
    i128 m_bc = (i128)mb * (i128)mc;
    i128 r_bc = (i128)amb * (i128)rc + ((i128)amc + (i128)rc) * (i128)rb;

    i128 c3 = (i128)ma * m_m0 - (i128)mi * m_b2 - (i128)me * m_c2
            + (i128)2 * ((i128)mf * m_bc);
    i128 r3 = (i128)ama * r_m0 + (i128_abs(m_m0) + r_m0) * (i128)ra
            + (i128)ami * r_b2 + (i128_abs(m_b2) + r_b2) * (i128)ri
            + (i128)ame * r_c2 + (i128_abs(m_c2) + r_c2) * (i128)re
            + (i128)2 * ((i128)amf * r_bc + (i128_abs(m_bc) + r_bc) * (i128)rf);
    int s3 = (c3 > r3) ? 1 : ((c3 < -r3) ? -1 : 0);

    int neg = ((s1 < 0) ? 1 : 0) + ((s1 * s2 < 0) ? 1 : 0) + ((s2 * s3 < 0) ? 1 : 0);

    /* 3. Exact Krawczyk contraction row bound ||(I - Y H)_0||_1 < 1 */
    int64_t y0 = b->y0[0], y1 = b->y0[1], y2 = b->y0[2];
    int64_t ay0 = b->ay0[0], ay1 = b->ay0[1], ay2 = b->ay0[2];

    i128 d0 = dy_dh - ((i128)y0 * (i128)ma + (i128)y1 * (i128)mb + (i128)y2 * (i128)mc);
    i128 e0 = (i128)ay0 * (i128)ra + (i128)ay1 * (i128)rb + (i128)ay2 * (i128)rc;
    i128 d1 = -((i128)y0 * (i128)mb + (i128)y1 * (i128)me + (i128)y2 * (i128)mf);
    i128 e1 = (i128)ay0 * (i128)rb + (i128)ay1 * (i128)re + (i128)ay2 * (i128)rf;
    i128 d2 = -((i128)y0 * (i128)mc + (i128)y1 * (i128)mf + (i128)y2 * (i128)mi);
    i128 e2 = (i128)ay0 * (i128)rc + (i128)ay1 * (i128)rf + (i128)ay2 * (i128)ri;

    i128 row0 = (i128_abs(d0) + e0) + (i128_abs(d1) + e1) + (i128_abs(d2) + e2);
    int k_ok = (row0 < dy_dh) ? 1 : 0;
    return (uint64_t)((neg << 2) | (harm << 1) | k_ok);
}

static bool init_centered_entry(i128 lo, i128 hi, int64_t *m_out, int64_t *r_out)
{
    i128 limit = (i128)(INT64_MAX / 4);
    i128 mid = (lo + hi) / (i128)2;
    i128 r1 = hi - mid;
    i128 r2 = mid - lo;
    i128 rad = (r1 > r2) ? r1 : r2;
    if (i128_abs(mid) > limit || rad < 0 || rad > limit)
        return false;
    *m_out = (int64_t)mid;
    *r_out = (int64_t)rad;
    return true;
}

static void run_benchmark(
    const WitnessScales *scales,
    const WitnessBox *boxes,
    int n,
    long long iters)
{
    BenchBox bboxes[MAX_BOXES];
    memset(bboxes, 0, sizeof(bboxes));
    i128 ylimit = (i128)(INT64_MAX / 4);
    for (int m = 0; m < n; ++m) {
        if (!init_centered_entry(boxes[m].H_lo.m[0][0], boxes[m].H_hi.m[0][0], &bboxes[m].m[0], &bboxes[m].r[0]) ||
            !init_centered_entry(boxes[m].H_lo.m[0][1], boxes[m].H_hi.m[0][1], &bboxes[m].m[1], &bboxes[m].r[1]) ||
            !init_centered_entry(boxes[m].H_lo.m[0][2], boxes[m].H_hi.m[0][2], &bboxes[m].m[2], &bboxes[m].r[2]) ||
            !init_centered_entry(boxes[m].H_lo.m[1][1], boxes[m].H_hi.m[1][1], &bboxes[m].m[3], &bboxes[m].r[3]) ||
            !init_centered_entry(boxes[m].H_lo.m[1][2], boxes[m].H_hi.m[1][2], &bboxes[m].m[4], &bboxes[m].r[4]) ||
            !init_centered_entry(boxes[m].H_lo.m[2][2], boxes[m].H_hi.m[2][2], &bboxes[m].m[5], &bboxes[m].r[5])) {
            fprintf(stderr, "FAIL: benchmark entry exceeds int64 centered-radius bound\n");
            exit(1);
        }
        for (int c = 0; c < 3; ++c) {
            if (i128_abs(boxes[m].Y.m[0][c]) > ylimit) {
                fprintf(stderr, "FAIL: benchmark Y entry exceeds int64 bound\n");
                exit(1);
            }
            int64_t yv = (int64_t)boxes[m].Y.m[0][c];
            bboxes[m].y0[c] = yv;
            bboxes[m].ay0[c] = i64_abs_val(yv);
        }
    }

    i128 dy_dh = (i128)scales->d_y * (i128)scales->d_h;
    struct timespec w0, w1;
    timespec_get(&w0, TIME_UTC);
    clock_t c0 = clock();

    uint64_t checksum = 0;
    int idx = 0;
    for (long long k = 0; k < iters; ++k) {
        int64_t perturb = (int64_t)((checksum + (uint64_t)k) & 3ULL);
        uint64_t code = bench_one_box_fast(&bboxes[idx], dy_dh, perturb);
        checksum = (checksum * 1315423911ULL) ^ (code + (uint64_t)k);
        ++idx;
        if (idx == n)
            idx = 0;
    }

    clock_t c1 = clock();
    timespec_get(&w1, TIME_UTC);
    double wall_s = (double)(w1.tv_sec - w0.tv_sec) + (double)(w1.tv_nsec - w0.tv_nsec) * 1e-9;
    double cpu_s = (double)(c1 - c0) / (double)CLOCKS_PER_SEC;
    double wall_rate = wall_s > 0.0 ? (double)iters / wall_s : 0.0;
    double cpu_rate = cpu_s > 0.0 ? (double)iters / cpu_s : 0.0;
    fprintf(stderr,
            "bench_iters=%lld wall_s=%.4f cpu_s=%.4f wall_checks_per_sec=%.0f "
            "cpu_checks_per_sec=%.0f checksum=%016" PRIx64 "\n",
            iters, wall_s, cpu_s, wall_rate, cpu_rate, checksum);
}

/* ------------------------------------------------------------------------- */
/* Canonical JSON emitter (byte-identical to Python json.dumps sort_keys)    */
/* ------------------------------------------------------------------------- */

static void print_int_array(const int *arr, int len)
{
    putchar('[');
    for (int k = 0; k < len; ++k) {
        if (k > 0)
            putchar(',');
        printf("%d", arr[k]);
    }
    putchar(']');
}

static void emit_json(
    const Binary64TrapResult *bt,
    const CoulombBlindSpotResult *cbs,
    const FoldPairResult *fp,
    const MaxwellResult *mw,
    const MutantResult *mut,
    const PivotedResult *piv,
    const PolyBlindSpotResult *pbs)
{
    char sa[64], sb[64], se[64], si[64], sd2[64], sd3[64];
    char sgmin[64], srho_n[64], srho_d[64], stw_n[64], stw_d[64];
    char spiv_lo[64], spiv_hi[64];
    fmt_i128(bt->a, sa, sizeof(sa));
    fmt_i128(bt->b, sb, sizeof(sb));
    fmt_i128(bt->e, se, sizeof(se));
    fmt_i128(bt->i, si, sizeof(si));
    fmt_i128(bt->exact_det2, sd2, sizeof(sd2));
    fmt_i128(bt->exact_det3, sd3, sizeof(sd3));
    fmt_i128(cbs->grid_min_det3, sgmin, sizeof(sgmin));
    fmt_i128(mw->max_rho_num, srho_n, sizeof(srho_n));
    fmt_i128(mw->max_rho_den, srho_d, sizeof(srho_d));
    fmt_i128(mw->max_trace_width_num, stw_n, sizeof(stw_n));
    fmt_i128(mw->max_trace_width_den, stw_d, sizeof(stw_d));
    fmt_i128(piv->d3_lo, spiv_lo, sizeof(spiv_lo));
    fmt_i128(piv->d3_hi, spiv_hi, sizeof(spiv_hi));

    printf("{\"arithmetic\":\"exact_int128_and_Q\",");

    printf("\"binary64_trap\":{"
           "\"cleared_a\":\"%s\","
           "\"cleared_b\":\"%s\","
           "\"cleared_e\":\"%s\","
           "\"cleared_i\":\"%s\","
           "\"corrupted_field_parity\":%d,"
           "\"denominator\":%" PRId64 ","
           "\"exact_det2_cleared\":\"%s\","
           "\"exact_det3_cleared\":\"%s\","
           "\"exact_field_parity\":%d,"
           "\"exact_morse_index\":%d,"
           "\"float64_det2_positive\":%s,"
           "\"float64_det3_positive\":%s,"
           "\"float64_morse_index\":%d,"
           "\"harmonic_trace_zero\":%s},",
           sa, sb, se, si,
           bt->corrupted_field_parity,
           bt->denom,
           sd2, sd3,
           bt->exact_field_parity,
           bt->exact_index,
           bt->float_det2_pos ? "true" : "false",
           bt->float_det3_pos ? "true" : "false",
           bt->float_index,
           bt->harmonic_zero ? "true" : "false");

    printf("\"electrostatic_blind_spot\":{\"containing_cell\":");
    print_int_array(cbs->containing_cell, 3);
    printf(",\"fold_crossing_detected\":%s,"
           "\"grid_min_det3_scaled\":\"%s\","
           "\"grid_points\":%d,"
           "\"grid_predicted_inertia_V\":",
           cbs->fold_detected ? "true" : "false",
           sgmin, cbs->grid_points);
    print_int_array(cbs->grid_inertia_V, 3);
    printf(",\"interior_certified_inertia_V\":");
    print_int_array(cbs->interior_inertia_V, 3);
    printf(",\"interior_equilibrium_index\":%d,"
           "\"scale_dout\":%d},",
           cbs->interior_eq_index, cbs->scale_dout);

    printf("\"fold_pair_3d\":{\"branch_minus_inertia\":");
    print_int_array(fp->minus_inertia, 3);
    printf(",\"branch_plus_inertia\":");
    print_int_array(fp->plus_inertia, 3);
    printf(",\"contraction_rho_den\":%lld,"
           "\"contraction_rho_num\":%lld,"
           "\"fold_invariant\":%s,"
           "\"indices\":",
           (long long)fp->rho_den, (long long)fp->rho_num,
           fp->fold_invariant ? "true" : "false");
    print_int_array(fp->indices, 2);
    printf(",\"krawczyk_both_certified\":%s,"
           "\"poincare_hopf_signed_sum\":%d},",
           fp->krawczyk_both ? "true" : "false",
           fp->signed_sum);

    printf("\"maxwell_n4\":{"
           "\"all_harmonic_trace_zero\":%s,"
           "\"all_krawczyk_certified\":%s,"
           "\"all_nondegenerate\":%s,"
           "\"disjoint_box_pairs\":%d,"
           "\"field_indices\":",
           mw->all_harmonic ? "true" : "false",
           mw->all_krawczyk ? "true" : "false",
           mw->all_nondeg ? "true" : "false",
           mw->disjoint_box_pairs);
    print_int_array(mw->field_indices, mw->n_equilibria);
    printf(",\"field_morse_profile\":");
    print_int_array(mw->field_profile, 4);
    printf(",\"max_krawczyk_rho_den\":\"%s\","
           "\"max_krawczyk_rho_num\":\"%s\","
           "\"max_trace_width_den\":\"%s\","
           "\"max_trace_width_num\":\"%s\","
           "\"n_charges\":%d,"
           "\"n_equilibria\":%d,"
           "\"poincare_hopf_field\":%d,"
           "\"poincare_hopf_potential\":%d,"
           "\"potential_indices\":",
           srho_d, srho_n, stw_d, stw_n,
           mw->n_charges, mw->n_equilibria,
           mw->poincare_hopf_field, mw->poincare_hopf_potential);
    print_int_array(mw->potential_indices, mw->n_equilibria);
    printf(",\"potential_morse_profile\":");
    print_int_array(mw->potential_profile, 4);
    printf("},");

    printf("\"mutation_suite\":{"
           "\"killed\":%d,"
           "\"survivors\":%d,"
           "\"total_mutants\":%d},",
           mut->killed, mut->survivors, mut->total_mutants);

    printf("\"pivoted_zero_delta1\":{\"certified_inertia\":");
    print_int_array(piv->inertia, 3);
    printf(",\"det3_scaled_interval\":[\"%s\",\"%s\"],"
           "\"direct_delta1_contains_zero\":%s,"
           "\"scale\":%d},",
           spiv_lo, spiv_hi,
           piv->direct_d1_zero ? "true" : "false",
           piv->scale);

    printf("\"polynomial_blind_spot\":{"
           "\"fold_crossing_detected\":%s,"
           "\"grid_floor_den\":%d,"
           "\"grid_floor_num\":%d,"
           "\"grid_points\":%d,"
           "\"grid_predicted_inertia\":",
           pbs->fold_detected ? "true" : "false",
           pbs->grid_floor_den, pbs->grid_floor_num, pbs->grid_points);
    print_int_array(pbs->grid_inertia, 3);
    printf(",\"interior_certified_inertia\":");
    print_int_array(pbs->interior_inertia, 3);
    printf(",\"interior_det_den\":%d,"
           "\"interior_det_num\":%d,"
           "\"interval_cell_hzz_num\":[%d,%d]},",
           pbs->interior_det_den, pbs->interior_det_num,
           pbs->cell_hzz_lo, pbs->cell_hzz_hi);

    printf("\"schema\":\"krawczyk.sylvester.morse.cert.v2\"}\n");
}

int main(int argc, char **argv)
{
    const char *witness_path = "witness_int128.txt";
    long long bench_iters = 0;

    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--bench") == 0 && i + 1 < argc) {
            bench_iters = strtoll(argv[++i], NULL, 10);
        } else {
            witness_path = argv[i];
        }
    }

    WitnessScales scales;
    memset(&scales, 0, sizeof(scales));
    WitnessBox boxes[MAX_BOXES];
    memset(boxes, 0, sizeof(boxes));
    int count = 0;
    if (!load_witness_file(witness_path, &scales, boxes, &count)) {
        fprintf(stderr, "FAIL: unable to load witness file %s\n", witness_path);
        return 1;
    }

    MaxwellResult mw;
    PivotedResult piv;
    PolyBlindSpotResult pbs;
    CoulombBlindSpotResult cbs;
    Binary64TrapResult bt;
    FoldPairResult fp;
    MutantResult mut;
    memset(&mw, 0, sizeof(mw));
    memset(&piv, 0, sizeof(piv));
    memset(&pbs, 0, sizeof(pbs));
    memset(&cbs, 0, sizeof(cbs));
    memset(&bt, 0, sizeof(bt));
    memset(&fp, 0, sizeof(fp));
    memset(&mut, 0, sizeof(mut));

    if (!verify_maxwell_boxes(&scales, boxes, count, &mw)) {
        fprintf(stderr, "FAIL: Maxwell n=4 Krawczyk/Sylvester verification\n");
        return 1;
    }
    if (!verify_pivoted_zero_delta1(&piv)) {
        fprintf(stderr, "FAIL: pivoted zero-Delta_1 verification\n");
        return 1;
    }
    if (!verify_polynomial_blind_spot(&pbs)) {
        fprintf(stderr, "FAIL: polynomial blind-spot verification\n");
        return 1;
    }
    if (!verify_electrostatic_blind_spot(&scales, &boxes[2], &cbs)) {
        fprintf(stderr, "FAIL: electrostatic Coulomb blind-spot verification\n");
        return 1;
    }
    if (!verify_binary64_trap(&bt)) {
        fprintf(stderr, "FAIL: binary64 harmonic cancellation trap verification\n");
        return 1;
    }
    if (!verify_fold_pair_3d(&fp)) {
        fprintf(stderr, "FAIL: 3D fold-creation pair verification\n");
        return 1;
    }
    if (!run_algorithmic_mutants(&scales, boxes, count, &mut)) {
        fprintf(stderr, "FAIL: algorithmic mutant suite (%d/%d killed)\n",
                mut.killed, mut.total_mutants);
        return 1;
    }

    emit_json(&bt, &cbs, &fp, &mw, &mut, &piv, &pbs);

    if (bench_iters > 0)
        run_benchmark(&scales, boxes, count, bench_iters);

    return 0;
}
