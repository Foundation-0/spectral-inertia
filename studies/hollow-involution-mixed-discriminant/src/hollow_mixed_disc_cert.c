/*
 * Strict ISO C11 independent verifier for Hollow-Involution Complementarity &
 * Non-Commuting Mixed-Discriminant Capacity Gap.
 *
 * Standards compliance:
 *   - Pure ISO C11 (-std=c11 -Wall -Wextra -Werror -pedantic)
 *   - Zero non-standard 128-bit integer extensions (pure 64-bit signed arithmetic)
 *   - Zero floating-point arithmetic in any verification path
 *   - Byte-identical canonical JSON output to python/verify_hollow_mixed_disc.py
 */

#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    int64_t a;
    int64_t b;
} QExt;

typedef struct {
    int64_t c[4];
} ZAlpha;

typedef struct {
    int64_t num;
    int64_t den;
} Frac;

static void die(const char *msg) {
    fprintf(stderr, "C11_VERIFY_FAIL: %s\n", msg);
    exit(1);
}

static void require_ok(int cond, const char *msg) {
    if (!cond) {
        die(msg);
    }
}

static int64_t i64_abs(int64_t x) {
    require_ok(x != INT64_MIN, "i64_abs overflow");
    return x < 0 ? -x : x;
}

static int64_t i64_isqrt_exact(int64_t n) {
    require_ok(n >= 0, "negative square root");
    int64_t r = 0;
    while (r < INT64_MAX && (r + 1) <= n / (r + 1)) {
        r++;
    }
    require_ok(r == 0 ? (n == 0) : (r == n / r && n % r == 0), "non-square integer scale");
    return r;
}

static int64_t i64_gcd(int64_t a, int64_t b) {
    int64_t x = i64_abs(a);
    int64_t y = i64_abs(b);
    while (y != 0) {
        int64_t t = x % y;
        x = y;
        y = t;
    }
    return x == 0 ? 1 : x;
}

static Frac frac_make(int64_t num, int64_t den) {
    require_ok(den != 0, "zero denominator");
    require_ok(num != INT64_MIN && den != INT64_MIN, "frac_make INT64_MIN overflow");
    if (den < 0) {
        num = -num;
        den = -den;
    }
    int64_t g = i64_gcd(num, den);
    Frac out;
    out.num = num / g;
    out.den = den / g;
    return out;
}

static Frac frac_add(Frac x, Frac y) {
    int64_t g = i64_gcd(x.den, y.den);
    int64_t num = x.num * (y.den / g) + y.num * (x.den / g);
    int64_t den = (x.den / g) * y.den;
    return frac_make(num, den);
}

static Frac frac_sub(Frac x, Frac y) {
    int64_t g = i64_gcd(x.den, y.den);
    int64_t num = x.num * (y.den / g) - y.num * (x.den / g);
    int64_t den = (x.den / g) * y.den;
    return frac_make(num, den);
}

static Frac frac_mul(Frac x, Frac y) {
    int64_t g1 = i64_gcd(x.num, y.den);
    int64_t g2 = i64_gcd(y.num, x.den);
    int64_t num = (x.num / g1) * (y.num / g2);
    int64_t den = (x.den / g2) * (y.den / g1);
    return frac_make(num, den);
}

static Frac frac_div(Frac x, Frac y) {
    require_ok(y.num != 0, "division by zero");
    Frac inv = frac_make(y.den, y.num);
    return frac_mul(x, inv);
}

static int frac_lt(Frac x, Frac y) {
    int64_t g = i64_gcd(x.den, y.den);
    return x.num * (y.den / g) < y.num * (x.den / g);
}

static int frac_eq(Frac x, Frac y) {
    return x.num == y.num && x.den == y.den;
}

/* Quadratic ring Z[sqrt(rad)] */
static QExt qext_add(QExt x, QExt y) {
    QExt r = {x.a + y.a, x.b + y.b};
    return r;
}

static QExt qext_sub(QExt x, QExt y) {
    QExt r = {x.a - y.a, x.b - y.b};
    return r;
}

static QExt qext_neg(QExt x) {
    QExt r = {-x.a, -x.b};
    return r;
}

static QExt qext_scale(int64_t s, QExt x) {
    QExt r = {s * x.a, s * x.b};
    return r;
}

static QExt qext_mul(QExt x, QExt y, int64_t rad) {
    QExt r = {x.a * y.a + rad * x.b * y.b, x.a * y.b + x.b * y.a};
    return r;
}

static int qext_eq(QExt x, QExt y) {
    return x.a == y.a && x.b == y.b;
}

/* Quartic ring Z[alpha]/(alpha^4 - 5*alpha^2 + 5) */
static ZAlpha za_add(ZAlpha x, ZAlpha y) {
    ZAlpha r;
    for (int i = 0; i < 4; ++i) r.c[i] = x.c[i] + y.c[i];
    return r;
}

static ZAlpha za_sub(ZAlpha x, ZAlpha y) {
    ZAlpha r;
    for (int i = 0; i < 4; ++i) r.c[i] = x.c[i] - y.c[i];
    return r;
}

static ZAlpha za_neg(ZAlpha x) {
    ZAlpha r;
    for (int i = 0; i < 4; ++i) r.c[i] = -x.c[i];
    return r;
}

static ZAlpha za_scale(int64_t s, ZAlpha x) {
    ZAlpha r;
    for (int i = 0; i < 4; ++i) r.c[i] = s * x.c[i];
    return r;
}

static ZAlpha za_mul(ZAlpha x, ZAlpha y) {
    int64_t p[7] = {0, 0, 0, 0, 0, 0, 0};
    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 4; ++j) {
            p[i + j] += x.c[i] * y.c[j];
        }
    }
    for (int k = 6; k >= 4; --k) {
        int64_t c = p[k];
        p[k] = 0;
        p[k - 2] += 5 * c;
        p[k - 4] -= 5 * c;
    }
    ZAlpha r = {{p[0], p[1], p[2], p[3]}};
    return r;
}

static int za_eq(ZAlpha x, ZAlpha y) {
    for (int i = 0; i < 4; ++i) {
        if (x.c[i] != y.c[i]) return 0;
    }
    return 1;
}

/* Exact small integer determinants & mixed discriminants */
static int64_t det2_i64(int64_t M[2][2]) {
    return M[0][0] * M[1][1] - M[0][1] * M[1][0];
}

static QExt det2_qext(QExt M[2][2], int64_t rad) {
    return qext_sub(qext_mul(M[0][0], M[1][1], rad), qext_mul(M[0][1], M[1][0], rad));
}

static QExt mixed_disc2_qext(QExt A[2][2], QExt B[2][2], int64_t rad) {
    QExt t1 = qext_mul(A[0][0], B[1][1], rad);
    QExt t2 = qext_mul(A[1][1], B[0][0], rad);
    QExt t3 = qext_mul(A[0][1], B[1][0], rad);
    QExt t4 = qext_mul(A[1][0], B[0][1], rad);
    return qext_sub(qext_sub(qext_add(t1, t2), t3), t4);
}

static int64_t det3_i64(int64_t M[3][3]) {
    return M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
         - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
         + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]);
}

static int64_t det4_i64(int64_t M[4][4]) {
    int64_t total = 0;
    for (int c = 0; c < 4; ++c) {
        int64_t sub[3][3];
        for (int r = 1; r < 4; ++r) {
            int col = 0;
            for (int j = 0; j < 4; ++j) {
                if (j == c) continue;
                sub[r - 1][col++] = M[r][j];
            }
        }
        int64_t term = M[0][c] * det3_i64(sub);
        total += (c % 2 == 0) ? term : -term;
    }
    return total;
}

static void mat3_add(int64_t A[3][3], int64_t B[3][3], int64_t out[3][3]) {
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j)
            out[i][j] = A[i][j] + B[i][j];
}

static void mat3_mul(int64_t A[3][3], int64_t B[3][3], int64_t out[3][3]) {
    for (int i = 0; i < 3; ++i) {
        for (int j = 0; j < 3; ++j) {
            int64_t s = 0;
            for (int k = 0; k < 3; ++k) s += A[i][k] * B[k][j];
            out[i][j] = s;
        }
    }
}

static int64_t mixed_disc3_i64(int64_t A[3][3], int64_t B[3][3], int64_t C[3][3]) {
    int64_t AB[3][3], AC[3][3], BC[3][3], ABC[3][3];
    mat3_add(A, B, AB);
    mat3_add(A, C, AC);
    mat3_add(B, C, BC);
    mat3_add(AB, C, ABC);
    return det3_i64(ABC) - det3_i64(AB) - det3_i64(AC) - det3_i64(BC)
         + det3_i64(A) + det3_i64(B) + det3_i64(C);
}

static int64_t e2_3_i64(int64_t M[3][3]) {
    return (M[0][0] * M[1][1] - M[0][1] * M[1][0])
         + (M[0][0] * M[2][2] - M[0][2] * M[2][0])
         + (M[1][1] * M[2][2] - M[1][2] * M[2][1]);
}

static int64_t frob_sq3(int64_t M[3][3]) {
    int64_t s = 0;
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j)
            s += M[i][j] * M[i][j];
    return s;
}

static int popcount_u32(unsigned int x) {
    int c = 0;
    while (x) {
        c += (int)(x & 1U);
        x >>= 1U;
    }
    return c;
}

/* Output bundle produced by exact verification */
typedef struct {
    int64_t ico_conf_sq_scalar;
    int ico_triples_total;
    int ico_pos_triples;
    int ico_neg_triples;
    int ico_comp_pairs;
    Frac mu_ico_lo;
    Frac mu_ico_hi;
    Frac ico_lift_lo;

    ZAlpha zalpha_minpoly_res;
    int64_t sqrt5_sq;
    int64_t pyth_pent_sum;
    ZAlpha eval_att_res;
    Frac a_lo_f;
    Frac a_hi_f;
    Frac mu_sharp_lo;
    Frac mu_sharp_hi;
    Frac sharp_lift_lo;
    int64_t paired_4x4_det;

    int64_t fwht8_scale_sq;
    int fwht8_comp_pairs;
    int fwht8_zero_blocks;
    Frac fwht8_blk_smin_sq;
    Frac fwht8_even_smin_sq;
    int64_t pyth4_scale_sq;
    Frac pyth4_01_smin_sq;
    Frac pyth4_03_smin_sq;

    int sweep_k[6];
    Frac sweep_eps[6];
    Frac sweep_D2[6];
    Frac sweep_two_exp_M[6];
    Frac sweep_gap[6];
    Frac sweep_ratio[6];
    Frac headline_eps;
    Frac headline_D2;
    Frac headline_two_exp_M;
    Frac headline_gap;
    Frac headline_ratio;
    int64_t gl2_det_sq;

    int64_t denom;
    int64_t comm_sq[3];
    Frac V_q;
    Frac var_sum_q;
    Frac v_plus_var_q;
    Frac D3_q;
    Frac D3_diag_q;
    Frac pooled_caelis_q;
    Frac bg_lhs_q;
    int64_t gl3_det_sq;
    int64_t D3_cong;

    int64_t d3_iis;
    int64_t d3_iss;
    int64_t d3_sss;
    int64_t d3_perm;
} CertResults;

static void verify_all(CertResults *out) {
    /* --- Family A, Witness A1: 6x3 Icosahedral ETF in Z[sqrt(5)] --- */
    const QExt z = {0, 0};
    const QExt two = {2, 0};
    const QExt p = {1, 1};
    const QExt mp = {-1, -1};
    const QExt V_ico[6][3] = {
        {z, two, p},
        {z, two, mp},
        {two, p, z},
        {two, mp, z},
        {p, z, two},
        {mp, z, two}
    };
    const QExt col_norm = {20, 4};
    const QExt row_norm = {10, 2};
    const QExt scale_c = {4, 4};

    for (int i = 0; i < 3; ++i) {
        for (int j = 0; j < 3; ++j) {
            QExt acc = z;
            for (int r = 0; r < 6; ++r) {
                acc = qext_add(acc, qext_mul(V_ico[r][i], V_ico[r][j], 5));
            }
            require_ok(qext_eq(acc, (i == j) ? col_norm : z), "V_ico^T V_ico");
        }
    }

    int64_t C_ico[6][6];
    for (int i = 0; i < 6; ++i) {
        for (int j = 0; j < 6; ++j) {
            QExt acc = z;
            for (int k = 0; k < 3; ++k) {
                acc = qext_add(acc, qext_mul(V_ico[i][k], V_ico[j][k], 5));
            }
            if (i == j) {
                require_ok(qext_eq(acc, row_norm), "V_ico row norm");
            }
            QExt val = qext_scale(2, acc);
            if (i == j) val = qext_sub(val, col_norm);
            if (qext_eq(val, z)) {
                C_ico[i][j] = 0;
            } else if (qext_eq(val, scale_c)) {
                C_ico[i][j] = 1;
            } else if (qext_eq(val, qext_neg(scale_c))) {
                C_ico[i][j] = -1;
            } else {
                die("Unexpected C_ico entry");
            }
        }
    }

    int64_t C_sq_diag = 0;
    for (int i = 0; i < 6; ++i) {
        require_ok(C_ico[i][i] == 0, "C_ico hollow");
        for (int j = 0; j < 6; ++j) {
            require_ok(C_ico[i][j] == C_ico[j][i], "C_ico symmetric");
            int64_t s = 0;
            for (int k = 0; k < 6; ++k) s += C_ico[i][k] * C_ico[k][j];
            require_ok(s == (i == j ? 5 : 0), "C_ico^2 == 5 I_6");
            if (i == 0 && j == 0) C_sq_diag = s;
        }
    }

    int pos_triples = 0, neg_triples = 0, comp_pairs = 0;
    for (int i0 = 0; i0 < 6; ++i0) {
        for (int i1 = i0 + 1; i1 < 6; ++i1) {
            for (int i2 = i1 + 1; i2 < 6; ++i2) {
                int S[3] = {i0, i1, i2};
                int Sc[3];
                int cidx = 0;
                for (int r = 0; r < 6; ++r) {
                    if (r != i0 && r != i1 && r != i2) Sc[cidx++] = r;
                }
                int64_t A[3][3], D[3][3], B[3][3], Bt[3][3];
                for (int u = 0; u < 3; ++u) {
                    for (int v = 0; v < 3; ++v) {
                        A[u][v] = C_ico[S[u]][S[v]];
                        D[u][v] = C_ico[Sc[u]][Sc[v]];
                        B[u][v] = C_ico[S[u]][Sc[v]];
                        Bt[u][v] = C_ico[Sc[u]][S[v]];
                    }
                }
                int64_t A2[3][3], BBt[3][3], AB[3][3], BD[3][3];
                mat3_mul(A, A, A2);
                mat3_mul(B, Bt, BBt);
                mat3_mul(A, B, AB);
                mat3_mul(B, D, BD);
                for (int u = 0; u < 3; ++u) {
                    for (int v = 0; v < 3; ++v) {
                        require_ok(A2[u][v] + BBt[u][v] == (u == v ? 5 : 0), "A^2+BB^T=5I");
                        require_ok(AB[u][v] + BD[u][v] == 0, "AB+BD=0");
                    }
                }
                int64_t wS = A[0][1]*A[0][1] + A[0][2]*A[0][2] + A[1][2]*A[1][2];
                int64_t wSc = D[0][1]*D[0][1] + D[0][2]*D[0][2] + D[1][2]*D[1][2];
                int64_t detS = det3_i64(A);
                int64_t detSc = det3_i64(D);
                require_ok(wS == 3 && wSc == 3, "Ico W == 3");
                require_ok(detS == -detSc, "Ico complementary det");
                require_ok(detS == 2 || detS == -2, "Ico det in {+2,-2}");
                for (int64_t t = -2; t <= 3; ++t) {
                    int64_t Mt[3][3];
                    for (int u = 0; u < 3; ++u)
                        for (int v = 0; v < 3; ++v)
                            Mt[u][v] = (u == v ? t : 0) - A[u][v];
                    int64_t cp = det3_i64(Mt);
                    int64_t exp_cp = (detS == 2) ? (t - 2) * (t + 1) * (t + 1)
                                                 : (t + 2) * (t - 1) * (t - 1);
                    require_ok(cp == exp_cp, "Ico charpoly factorization");
                }
                if (detS == 2) pos_triples++; else neg_triples++;
                if (S[0] < Sc[0]) comp_pairs++;
            }
        }
    }
    require_ok(pos_triples == 10 && neg_triples == 10 && comp_pairs == 10, "Ico counts");

    /* --- Family A, Witness A2: Z[alpha]/(alpha^4 - 5*alpha^2 + 5) & 8-digit rational bracket --- */
    const ZAlpha zero_a = {{0, 0, 0, 0}};
    const ZAlpha one_a = {{1, 0, 0, 0}};
    const ZAlpha alpha = {{0, 1, 0, 0}};
    ZAlpha alpha2 = za_mul(alpha, alpha);
    ZAlpha alpha3 = za_mul(alpha2, alpha);
    ZAlpha alpha4 = za_mul(alpha2, alpha2);
    ZAlpha mp_res = za_add(za_sub(alpha4, za_scale(5, alpha2)), za_scale(5, one_a));
    require_ok(za_eq(mp_res, zero_a), "ZAlpha minpoly");

    ZAlpha sqrt5_a = za_sub(za_scale(5, one_a), za_scale(2, alpha2));
    ZAlpha sqrt5_sq_a = za_mul(sqrt5_a, sqrt5_a);
    ZAlpha five_a = {{5, 0, 0, 0}};
    require_ok(za_eq(sqrt5_sq_a, five_a), "sqrt5^2 == 5 in ZAlpha");

    ZAlpha two_c = za_sub(za_scale(2, one_a), alpha2);
    ZAlpha two_rstar = za_sub(za_scale(3, alpha), alpha3);
    ZAlpha pyth_pent = za_add(za_mul(two_c, two_c), za_mul(two_rstar, two_rstar));
    ZAlpha four_a = {{4, 0, 0, 0}};
    require_ok(za_eq(pyth_pent, four_a), "(2c)^2 + (2r*)^2 == 4");

    ZAlpha neg_a = za_neg(alpha);
    ZAlpha eval_att = za_sub(
        za_sub(za_mul(neg_a, za_mul(neg_a, neg_a)), za_scale(3, neg_a)),
        two_rstar);
    require_ok(za_eq(eval_att, zero_a), "Sharp attainment root");

    const int64_t s_scale = 100000000LL;
    const int64_t s5_lo = 223606797LL;
    const int64_t s5_hi = 223606798LL;
    require_ok(s5_lo * s5_lo < 5LL * s_scale * s_scale, "sqrt5 lo");
    require_ok(5LL * s_scale * s_scale < s5_hi * s5_hi, "sqrt5 hi");

    const int64_t d_lo_num = 5LL * s_scale - s5_hi;
    const int64_t d_hi_num = 5LL * s_scale - s5_lo;
    const int64_t a_lo = 58778525LL;
    const int64_t a_hi = 58778526LL;
    require_ok(8LL * a_lo * a_lo < d_lo_num * s_scale, "sin(pi/5) lo");
    require_ok(d_hi_num * s_scale < 8LL * a_hi * a_hi, "sin(pi/5) hi");

    Frac mu_sharp_lo = frac_make(s_scale - a_hi, 2LL * s_scale);
    Frac mu_sharp_hi = frac_make(s_scale - a_lo, 2LL * s_scale);
    Frac mu_ico_lo = frac_make(5LL * s_scale - s5_hi, 10LL * s_scale);
    Frac mu_ico_hi = frac_make(5LL * s_scale - s5_lo, 10LL * s_scale);
    Frac gtz_gen = frac_make(1, 6);
    Frac evko_bnd = frac_make(9, 50);
    require_ok(frac_lt(gtz_gen, evko_bnd), "1/6 < 9/50");
    require_ok(frac_lt(evko_bnd, mu_sharp_lo), "9/50 < mu_sharp_lo");
    require_ok(frac_lt(mu_sharp_lo, mu_sharp_hi), "mu_sharp_lo < mu_sharp_hi");
    require_ok(frac_lt(mu_sharp_hi, mu_ico_lo), "mu_sharp_hi < mu_ico_lo");
    require_ok(frac_lt(mu_ico_lo, mu_ico_hi), "mu_ico_lo < mu_ico_hi");

    Frac sharp_lift_lo = frac_sub(frac_mul(frac_make(6, 1), mu_sharp_lo), frac_make(1, 1));
    Frac ico_lift_lo = frac_sub(frac_mul(frac_make(6, 1), mu_ico_lo), frac_make(1, 1));
    require_ok(frac_lt(frac_make(236644, 1000000), sharp_lift_lo), "sharp lift > 23.6644%");
    require_ok(frac_lt(frac_make(658359, 1000000), ico_lift_lo), "ico lift > 65.8359%");

    const int64_t mv = 3, nv = 5, xv = 2, yv = -7, zv = 11, wv = 13;
    int64_t B4[4][4] = {
        {0, mv, xv, yv},
        {mv, 0, zv, wv},
        {xv, zv, 0, nv},
        {yv, wv, nv, 0}
    };
    int64_t det_b4 = det4_i64(B4);
    int64_t form_b4 = (mv*nv)*(mv*nv) + (xv*wv - yv*zv)*(xv*wv - yv*zv)
                    - 2*mv*nv*(xv*wv + yv*zv);
    require_ok(det_b4 == form_b4, "4x4 paired block determinant");

    /* --- Family A, Witness A3: Exact FWHT 8x4 & Pythagorean 4x2 frames --- */
    const unsigned int chars[4] = {0U, 1U, 2U, 4U};
    int64_t V8[8][4];
    for (unsigned int x = 0; x < 8U; ++x) {
        for (int j = 0; j < 4; ++j) {
            V8[x][j] = (popcount_u32(x & chars[j]) & 1) ? -1 : 1;
        }
    }
    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 4; ++j) {
            int64_t s = 0;
            for (int r = 0; r < 8; ++r) s += V8[r][i] * V8[r][j];
            require_ok(s == (i == j ? 8 : 0), "V8^T V8 == 8 I_4");
        }
    }
    int64_t K8[8][8];
    for (int i = 0; i < 8; ++i) {
        for (int j = 0; j < 8; ++j) {
            int64_t s = 0;
            for (int k = 0; k < 4; ++k) s += V8[i][k] * V8[j][k];
            if (i == j) require_ok(s == 4, "V8 row norm == 4");
            require_ok((s % 2) == 0, "VVt8 even");
            K8[i][j] = s / 2 - (i == j ? 2 : 0);
        }
    }
    int64_t fwht8_scale_sq = 0;
    for (int i = 0; i < 8; ++i) {
        require_ok(K8[i][i] == 0, "K8 hollow");
        for (int j = 0; j < 8; ++j) {
            require_ok(K8[i][j] == K8[j][i], "K8 symmetric");
            int64_t s = 0;
            for (int k = 0; k < 8; ++k) s += K8[i][k] * K8[k][j];
            require_ok(s == (i == j ? 4 : 0), "K8^2 == 4 I_8");
            if (i == 0 && j == 0) fwht8_scale_sq = s;
        }
    }
    int64_t fwht8_scale = i64_isqrt_exact(fwht8_scale_sq);
    const int64_t v_null[4] = {1, -1, -1, 1};
    int64_t ray_blk_num = 0, ray_blk_den = 0;
    for (int i = 0; i < 4; ++i) {
        int64_t s = 0;
        for (int j = 0; j < 4; ++j) s += K8[i][j] * v_null[j];
        require_ok(s == -fwht8_scale * v_null[i], "FWHT block {0,1,2,3} null vector");
        ray_blk_num += v_null[i] * s;
        ray_blk_den += v_null[i] * v_null[i];
    }
    Frac lam_blk_q = frac_make(ray_blk_num, ray_blk_den);
    Frac fwht8_blk_smin_sq = frac_div(
        frac_add(frac_make(1, 1), frac_div(lam_blk_q, frac_make(fwht8_scale, 1))),
        frac_make(2, 1));

    const int S_even[4] = {0, 3, 5, 6};
    const int S_odd[4] = {1, 2, 4, 7};
    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 4; ++j) {
            require_ok(K8[S_even[i]][S_even[j]] == 0, "K8_even == 0");
            require_ok(K8[S_odd[i]][S_odd[j]] == 0, "K8_odd == 0");
        }
    }
    Frac lam_even_q = frac_make(K8[S_even[0]][S_even[0]], 1);
    Frac fwht8_even_smin_sq = frac_div(
        frac_add(frac_make(1, 1), frac_div(lam_even_q, frac_make(fwht8_scale, 1))),
        frac_make(2, 1));
    int fwht8_comp_pairs = 0, fwht8_zero_blocks = 0;
    for (unsigned int mask = 0; mask < 256U; ++mask) {
        if (popcount_u32(mask) != 4) continue;
        int S[4], Sc[4], si = 0, sci = 0;
        for (int r = 0; r < 8; ++r) {
            if ((mask >> (unsigned int)r) & 1U) S[si++] = r;
            else Sc[sci++] = r;
        }
        int64_t A[4][4], D[4][4], B[4][4];
        int all_zero = 1;
        int64_t fA = 0, fD = 0;
        for (int u = 0; u < 4; ++u) {
            for (int v = 0; v < 4; ++v) {
                A[u][v] = K8[S[u]][S[v]];
                D[u][v] = K8[Sc[u]][Sc[v]];
                B[u][v] = K8[S[u]][Sc[v]];
                if (A[u][v] != 0) all_zero = 0;
                fA += A[u][v] * A[u][v];
                fD += D[u][v] * D[u][v];
            }
        }
        for (int u = 0; u < 4; ++u) {
            for (int v = 0; v < 4; ++v) {
                int64_t s1 = 0, s2 = 0;
                for (int k = 0; k < 4; ++k) {
                    s1 += A[u][k] * A[k][v] + B[u][k] * B[v][k];
                    s2 += A[u][k] * B[k][v] + B[u][k] * D[k][v];
                }
                require_ok(s1 == (u == v ? 4 : 0), "K8 block A^2+BB^T=4I");
                require_ok(s2 == 0, "K8 block AB+BD=0");
            }
        }
        require_ok(fA == fD, "K8 complementary frobSq");
        require_ok(det4_i64(A) == det4_i64(D), "K8 complementary det4");
        if (all_zero) fwht8_zero_blocks++;
        if (S[0] < Sc[0]) fwht8_comp_pairs++;
    }
    require_ok(fwht8_comp_pairs == 35 && fwht8_zero_blocks == 2, "FWHT8 pair/zero counts");

    const int64_t K4[4][4] = {
        {0, 3, 4, 0},
        {3, 0, 0, -4},
        {4, 0, 0, 3},
        {0, -4, 3, 0}
    };
    int64_t pyth4_scale_sq = 0;
    for (int i = 0; i < 4; ++i) {
        require_ok(K4[i][i] == 0, "K4 hollow");
        for (int j = 0; j < 4; ++j) {
            require_ok(K4[i][j] == K4[j][i], "K4 symmetric");
            int64_t s = 0;
            for (int k = 0; k < 4; ++k) s += K4[i][k] * K4[k][j];
            require_ok(s == (i == j ? 25 : 0), "K4^2 == 25 I_4");
            if (i == 0 && j == 0) pyth4_scale_sq = s;
        }
    }
    int64_t pyth4_scale = i64_isqrt_exact(pyth4_scale_sq);
    require_ok(K4[0][3] == 0 && K4[3][0] == 0, "K4[{0,3}] == 0");
    int64_t K4_01[2][2] = {{K4[0][0], K4[0][1]}, {K4[1][0], K4[1][1]}};
    int64_t K4_23[2][2] = {{K4[2][2], K4[2][3]}, {K4[3][2], K4[3][3]}};
    require_ok(det2_i64(K4_01) == -9 && det2_i64(K4_23) == -9, "K4 complementary 2x2 det");
    const int64_t vp01[2] = {1, -1};
    int64_t ray_p01_num = 0, ray_p01_den = 0;
    for (int i = 0; i < 2; ++i) {
        int64_t s = K4_01[i][0] * vp01[0] + K4_01[i][1] * vp01[1];
        require_ok(s == -3 * vp01[i], "K4[{0,1}] min eigenvector");
        ray_p01_num += vp01[i] * s;
        ray_p01_den += vp01[i] * vp01[i];
    }
    Frac lam_p01_q = frac_make(ray_p01_num, ray_p01_den);
    Frac pyth4_01_smin_sq = frac_div(
        frac_add(frac_make(1, 1), frac_div(lam_p01_q, frac_make(pyth4_scale, 1))),
        frac_make(2, 1));
    Frac lam_p03_q = frac_make(K4[0][0], 1);
    Frac pyth4_03_smin_sq = frac_div(
        frac_add(frac_make(1, 1), frac_div(lam_p03_q, frac_make(pyth4_scale, 1))),
        frac_make(2, 1));

    /* --- Family B, Witness B1: #1707 n=2 non-commuting blowup in Z[sqrt(3)] --- */
    QExt P4[2][2] = {{{4, 0}, {0, 0}}, {{0, 0}, {0, 0}}};
    QExt R4[2][2] = {{{3, 0}, {0, 1}}, {{0, 1}, {1, 0}}};
    require_ok(qext_eq(P4[0][1], P4[1][0]), "P4 symmetric");
    require_ok(qext_eq(R4[0][1], R4[1][0]), "R4 symmetric");
    for (int i = 0; i < 2; ++i) {
        for (int j = 0; j < 2; ++j) {
            QExt sp = z, sr = z;
            for (int k = 0; k < 2; ++k) {
                sp = qext_add(sp, qext_mul(P4[i][k], P4[k][j], 3));
                sr = qext_add(sr, qext_mul(R4[i][k], R4[k][j], 3));
            }
            require_ok(qext_eq(sp, qext_scale(4, P4[i][j])), "P4^2 == 4 P4");
            require_ok(qext_eq(sr, qext_scale(4, R4[i][j])), "R4^2 == 4 R4");
        }
    }
    require_ok(qext_eq(det2_qext(P4, 3), z) && qext_eq(det2_qext(R4, 3), z), "proj det=0");
    QExt D4[2][2];
    for (int i = 0; i < 2; ++i)
        for (int j = 0; j < 2; ++j)
            D4[i][j] = qext_sub(R4[i][j], P4[i][j]);
    require_ok(qext_eq(qext_add(D4[0][0], D4[1][1]), z), "tr(R4-P4)=0");
    for (int i = 0; i < 2; ++i) {
        for (int j = 0; j < 2; ++j) {
            QExt s = z;
            for (int k = 0; k < 2; ++k) s = qext_add(s, qext_mul(D4[i][k], D4[k][j], 3));
            QExt exp_e = (i == j) ? (QExt){4, 0} : z;
            require_ok(qext_eq(s, exp_e), "(R4-P4)^2 == 4 I");
        }
    }

    const int ks[6] = {1, 2, 4, 8, 12, 16};
    for (int idx = 0; idx < 6; ++idx) {
        int64_t k = ks[idx];
        int64_t d = 4LL * k * k;
        QExt A1[2][2];
        QExt A2[2][2];
        QExt A1_closed[2][2] = {{{4 * d, 0}, {0, 0}}, {{0, 0}, {4, 0}}};
        QExt A2_closed[2][2] = {{{3 * d + 1, 0}, {0, d - 1}}, {{0, d - 1}, {d + 3, 0}}};
        for (int i = 0; i < 2; ++i) {
            for (int j = 0; j < 2; ++j) {
                QExt diag4 = (i == j) ? (QExt){4, 0} : z;
                A1[i][j] = qext_add(qext_scale(d - 1, P4[i][j]), diag4);
                A2[i][j] = qext_add(qext_scale(d - 1, R4[i][j]), diag4);
                require_ok(qext_eq(A1[i][j], A1_closed[i][j]), "A1 closed form");
                require_ok(qext_eq(A2[i][j], A2_closed[i][j]), "A2 closed form");
            }
        }
        QExt det_exp = {16 * d, 0};
        require_ok(qext_eq(det2_qext(A1, 3), det_exp), "det(A1)");
        require_ok(qext_eq(det2_qext(A2, 3), det_exp), "det(A2)");

        /* Commutator [A1, A2] */
        QExt ab01 = qext_add(qext_mul(A1[0][0], A2[0][1], 3), qext_mul(A1[0][1], A2[1][1], 3));
        QExt ba01 = qext_add(qext_mul(A2[0][0], A1[0][1], 3), qext_mul(A2[0][1], A1[1][1], 3));
        QExt comm01 = qext_sub(ab01, ba01);
        QExt comm_exp = {0, 4 * (d - 1) * (d - 1)};
        require_ok(qext_eq(comm01, comm_exp), "commutator [A1, A2]");

        QExt md_s = mixed_disc2_qext(A1, A2, 3);
        QExt sumA[2][2];
        for (int i = 0; i < 2; ++i)
            for (int j = 0; j < 2; ++j)
                sumA[i][j] = qext_add(A1[i][j], A2[i][j]);
        QExt md_ie = qext_sub(qext_sub(det2_qext(sumA, 3), det2_qext(A1, 3)), det2_qext(A2, 3));
        require_ok(qext_eq(md_s, md_ie), "2x2 inclusion-exclusion");
        QExt md_exp = {4 * (d * d + 6 * d + 1), 0};
        require_ok(qext_eq(md_s, md_exp), "D2 formula");

        Frac D2_q = frac_make(md_s.a, 16LL * d * d);
        Frac eps_q = frac_make(1, d);
        Frac two_exp_M_q = frac_make(1, k);
        Frac gap_q = frac_sub(D2_q, two_exp_M_q);
        Frac ratio_q = frac_div(D2_q, two_exp_M_q);
        require_ok(frac_lt(frac_make(k, 4), ratio_q), "ratio > k/4");
        if (k >= 4) require_ok(frac_lt(frac_make(0, 1), gap_q), "gap > 0 for k >= 4");

        out->sweep_k[idx] = (int)k;
        out->sweep_eps[idx] = eps_q;
        out->sweep_D2[idx] = D2_q;
        out->sweep_two_exp_M[idx] = two_exp_M_q;
        out->sweep_gap[idx] = gap_q;
        out->sweep_ratio[idx] = ratio_q;

        if (k == 8) {
            require_ok(frac_eq(D2_q, frac_make(67073, 262144)), "k=8 D2");
            require_ok(frac_eq(gap_q, frac_make(34305, 262144)), "k=8 gap");
            /* Integer congruence matrix invertible over Q (det = 3, det^2 = 9) */
            QExt T2[2][2] = {{{2, 0}, {1, 0}}, {{1, 0}, {2, 0}}};
            QExt det_t2 = det2_qext(T2, 3);
            require_ok(det_t2.b == 0 && det_t2.a == 3, "det(T2)==3");
            int64_t gl2_det_sq = det_t2.a * det_t2.a;
            QExt TA1[2][2], TA2[2][2], A1t[2][2], A2t[2][2];
            for (int i = 0; i < 2; ++i) {
                for (int j = 0; j < 2; ++j) {
                    QExt s1 = z, s2 = z;
                    for (int m = 0; m < 2; ++m) {
                        s1 = qext_add(s1, qext_mul(T2[i][m], A1[m][j], 3));
                        s2 = qext_add(s2, qext_mul(T2[i][m], A2[m][j], 3));
                    }
                    TA1[i][j] = s1;
                    TA2[i][j] = s2;
                }
            }
            for (int i = 0; i < 2; ++i) {
                for (int j = 0; j < 2; ++j) {
                    QExt s1 = z, s2 = z;
                    for (int m = 0; m < 2; ++m) {
                        s1 = qext_add(s1, qext_mul(TA1[i][m], T2[j][m], 3));
                        s2 = qext_add(s2, qext_mul(TA2[i][m], T2[j][m], 3));
                    }
                    A1t[i][j] = s1;
                    A2t[i][j] = s2;
                }
            }
            require_ok(qext_eq(mixed_disc2_qext(A1t, A2t, 3), qext_scale(gl2_det_sq, md_s)),
                       "GL_2 congruence");
            out->headline_eps = eps_q;
            out->headline_D2 = D2_q;
            out->headline_two_exp_M = two_exp_M_q;
            out->headline_gap = gap_q;
            out->headline_ratio = ratio_q;
            out->gl2_det_sq = gl2_det_sq;
        }
    }

    /* --- Family B, Witness B2: #1702 n=3 Householder (1,1,1) rational PSD triple --- */
    int64_t Bs[3][3][3] = {
        {{10, -2, -2}, {-2, 4, 4}, {-2, 4, 4}},
        {{4, -2, 4}, {-2, 10, -2}, {4, -2, 4}},
        {{4, 4, -2}, {4, 4, -2}, {-2, -2, 10}}
    };
    int64_t frob_sum_18 = 0;
    int64_t var_sum_18 = 0;
    for (int idx = 0; idx < 3; ++idx) {
        int64_t (*B)[3] = Bs[idx];
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j)
                require_ok(B[i][j] == B[j][i], "B symmetric");
        require_ok(B[0][0] + B[1][1] + B[2][2] == 18, "tr(B) == 18");
        require_ok(B[0][0] >= 0 && B[1][1] >= 0 && B[2][2] >= 0, "B diag >= 0");
        require_ok(B[0][0]*B[1][1] - B[0][1]*B[1][0] >= 0, "B minor 01 >= 0");
        require_ok(B[0][0]*B[2][2] - B[0][2]*B[2][0] >= 0, "B minor 02 >= 0");
        require_ok(B[1][1]*B[2][2] - B[1][2]*B[2][1] >= 0, "B minor 12 >= 0");
        require_ok(det3_i64(B) >= 0, "det3(B) >= 0");
        frob_sum_18 += frob_sq3(B);
        var_sum_18 += 2 * e2_3_i64(B);
    }
    int64_t denom = Bs[0][0][0] + Bs[0][1][1] + Bs[0][2][2];
    int64_t B_sum[3][3];
    for (int i = 0; i < 3; ++i) {
        for (int j = 0; j < 3; ++j) {
            B_sum[i][j] = Bs[0][i][j] + Bs[1][i][j] + Bs[2][i][j];
            require_ok(B_sum[i][j] == (i == j ? denom : 0), "B1+B2+B3 == 18 I");
        }
    }

    const int pairs[3][2] = {{0, 1}, {0, 2}, {1, 2}};
    for (int p_i = 0; p_i < 3; ++p_i) {
        int64_t ab[3][3], ba[3][3], diff[3][3];
        mat3_mul(Bs[pairs[p_i][0]], Bs[pairs[p_i][1]], ab);
        mat3_mul(Bs[pairs[p_i][1]], Bs[pairs[p_i][0]], ba);
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j)
                diff[i][j] = ab[i][j] - ba[i][j];
        int64_t csq = frob_sq3(diff);
        require_ok(csq > 0, "Householder non-commuting");
        out->comm_sq[p_i] = csq;
    }

    int64_t denom2 = denom * denom;
    int64_t denom3 = denom2 * denom;
    int64_t V_18 = frob_sum_18 - denom2;
    require_ok(V_18 + var_sum_18 == 2 * denom2, "V + sum Var == 2");
    Frac V_q = frac_make(V_18, denom2);
    Frac var_sum_q = frac_make(var_sum_18, denom2);
    Frac v_plus_var_q = frac_add(V_q, var_sum_q);
    require_ok(frac_eq(V_q, frac_make(2, 3)) && frac_eq(var_sum_q, frac_make(4, 3)), "V, var_sum");

    int64_t D3_18 = mixed_disc3_i64(Bs[0], Bs[1], Bs[2]);
    require_ok(mixed_disc3_i64(Bs[1], Bs[0], Bs[2]) == D3_18, "S3 sym 1");
    require_ok(mixed_disc3_i64(Bs[0], Bs[2], Bs[1]) == D3_18, "S3 sym 2");

    int64_t Bd[3][3][3];
    for (int idx = 0; idx < 3; ++idx)
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j)
                Bd[idx][i][j] = (i == j) ? Bs[idx][i][j] : 0;
    int64_t D3_diag_18 = mixed_disc3_i64(Bd[0], Bd[1], Bd[2]);
    require_ok(D3_18 == 1944 && D3_diag_18 == 1608, "D3_18 and D3_diag_18");

    Frac D3_q = frac_make(D3_18, denom3);
    Frac D3_diag_q = frac_make(D3_diag_18, denom3);
    int64_t det_bsum = det3_i64(B_sum);
    int64_t pool_den = (3 * denom) * (3 * denom) * (3 * denom);
    Frac pooled_caelis_q = frac_make(6 * det_bsum, pool_den);
    require_ok(frac_eq(pooled_caelis_q, frac_make(2, 9)), "Pooled 6*det((A1+A2+A3)/3) == 2/9");
    require_ok(frac_lt(pooled_caelis_q, D3_diag_q) && frac_lt(D3_diag_q, D3_q), "3x3 hierarchy");

    Frac bg_lhs_q = frac_mul(D3_q, frac_sub(frac_make(1, 1), frac_div(V_q, frac_make(50, 1))));
    require_ok(frac_eq(bg_lhs_q, frac_make(74, 225)) && frac_lt(pooled_caelis_q, bg_lhs_q),
               "Bapat-Gurvits stability");

    /* Integer congruence matrix invertible over Q (det = 2, det^2 = 4) */
    int64_t T3[3][3] = {{1, 1, 0}, {0, 2, 1}, {0, 0, 1}};
    int64_t T3t[3][3];
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j)
            T3t[i][j] = T3[j][i];
    int64_t det_t3 = det3_i64(T3);
    require_ok(det_t3 == 2, "det(T3)==2");
    int64_t gl3_det_sq = det_t3 * det_t3;
    int64_t Bt[3][3][3];
    for (int idx = 0; idx < 3; ++idx) {
        int64_t tmp[3][3];
        mat3_mul(T3, Bs[idx], tmp);
        mat3_mul(tmp, T3t, Bt[idx]);
    }
    int64_t D3_cong = mixed_disc3_i64(Bt[0], Bt[1], Bt[2]);
    require_ok(D3_cong == gl3_det_sq * D3_18, "GL_3 congruence");

    /* e_1, e_2, e_3 polarization + diagonal permanent */
    int64_t I3[3][3] = {{1, 0, 0}, {0, 1, 0}, {0, 0, 1}};
    int64_t St[3][3] = {{3, 1, -2}, {1, 5, 2}, {-2, 2, 4}};
    int64_t d3_iis = mixed_disc3_i64(I3, I3, St);
    int64_t d3_iss = mixed_disc3_i64(I3, St, St);
    int64_t d3_sss = mixed_disc3_i64(St, St, St);
    require_ok(d3_iis == 2 * (St[0][0] + St[1][1] + St[2][2]), "D3(I,I,S)=2 e1");
    require_ok(d3_iss == 2 * e2_3_i64(St), "D3(I,S,S)=2 e2");
    require_ok(d3_sss == 6 * det3_i64(St), "D3(S,S,S)=6 e3");

    int64_t da[3][3] = {{2, 0, 0}, {0, 3, 0}, {0, 0, 5}};
    int64_t db[3][3] = {{7, 0, 0}, {0, 11, 0}, {0, 0, 13}};
    int64_t dc[3][3] = {{17, 0, 0}, {0, 19, 0}, {0, 0, 23}};
    int64_t d3_perm = mixed_disc3_i64(da, db, dc);
    const int64_t perm_exp = 2*11*23 + 2*13*19 + 3*7*23 + 3*13*17 + 5*7*19 + 5*11*17;
    require_ok(d3_perm == perm_exp, "3x3 diagonal permanent");

    out->ico_conf_sq_scalar = C_sq_diag;
    out->ico_triples_total = pos_triples + neg_triples;
    out->ico_pos_triples = pos_triples;
    out->ico_neg_triples = neg_triples;
    out->ico_comp_pairs = comp_pairs;
    out->mu_ico_lo = mu_ico_lo;
    out->mu_ico_hi = mu_ico_hi;
    out->ico_lift_lo = ico_lift_lo;

    out->zalpha_minpoly_res = mp_res;
    out->sqrt5_sq = sqrt5_sq_a.c[0];
    out->pyth_pent_sum = pyth_pent.c[0];
    out->eval_att_res = eval_att;
    out->a_lo_f = frac_make(a_lo, s_scale);
    out->a_hi_f = frac_make(a_hi, s_scale);
    out->mu_sharp_lo = mu_sharp_lo;
    out->mu_sharp_hi = mu_sharp_hi;
    out->sharp_lift_lo = sharp_lift_lo;
    out->paired_4x4_det = det_b4;

    out->fwht8_scale_sq = fwht8_scale_sq;
    out->fwht8_comp_pairs = fwht8_comp_pairs;
    out->fwht8_zero_blocks = fwht8_zero_blocks;
    out->fwht8_blk_smin_sq = fwht8_blk_smin_sq;
    out->fwht8_even_smin_sq = fwht8_even_smin_sq;
    out->pyth4_scale_sq = pyth4_scale_sq;
    out->pyth4_01_smin_sq = pyth4_01_smin_sq;
    out->pyth4_03_smin_sq = pyth4_03_smin_sq;

    out->denom = denom;
    out->V_q = V_q;
    out->var_sum_q = var_sum_q;
    out->v_plus_var_q = v_plus_var_q;
    out->D3_q = D3_q;
    out->D3_diag_q = D3_diag_q;
    out->pooled_caelis_q = pooled_caelis_q;
    out->bg_lhs_q = bg_lhs_q;
    out->gl3_det_sq = gl3_det_sq;
    out->D3_cong = D3_cong;

    out->d3_iis = d3_iis;
    out->d3_iss = d3_iss;
    out->d3_sss = d3_sss;
    out->d3_perm = d3_perm;
}

static void emit_json(FILE *fp, const CertResults *r) {
    fprintf(fp, "{\n");
    fprintf(fp, "  \"family_a\": {\n");
    fprintf(fp, "    \"fwht_8x4_and_pyth_4x2\": {\n");
    fprintf(fp, "      \"fwht8_block_0123_sigma_min_sq\": \"%" PRId64 "/%" PRId64 "\",\n",
            r->fwht8_blk_smin_sq.num, r->fwht8_blk_smin_sq.den);
    fprintf(fp, "      \"fwht8_complementary_pairs_verified\": %d,\n", r->fwht8_comp_pairs);
    fprintf(fp, "      \"fwht8_even_0356_sigma_min_sq\": \"%" PRId64 "/%" PRId64 "\",\n",
            r->fwht8_even_smin_sq.num, r->fwht8_even_smin_sq.den);
    fprintf(fp, "      \"fwht8_scale_sq\": %" PRId64 ",\n", r->fwht8_scale_sq);
    fprintf(fp, "      \"fwht8_zero_block_count\": %d,\n", r->fwht8_zero_blocks);
    fprintf(fp, "      \"pyth4_block_01_sigma_min_sq\": \"%" PRId64 "/%" PRId64 "\",\n",
            r->pyth4_01_smin_sq.num, r->pyth4_01_smin_sq.den);
    fprintf(fp, "      \"pyth4_block_03_sigma_min_sq\": \"%" PRId64 "/%" PRId64 "\",\n",
            r->pyth4_03_smin_sq.num, r->pyth4_03_smin_sq.den);
    fprintf(fp, "      \"pyth4_scale_sq\": %" PRId64 "\n", r->pyth4_scale_sq);
    fprintf(fp, "    },\n");
    fprintf(fp, "    \"icosahedral_etf_6x3\": {\n");
    fprintf(fp, "      \"complementary_pairs_verified\": %d,\n", r->ico_comp_pairs);
    fprintf(fp, "      \"conference_sq_scalar\": %" PRId64 ",\n", r->ico_conf_sq_scalar);
    fprintf(fp, "      \"lift_over_one_sixth_lower\": \"%" PRId64 "/%" PRId64 "\",\n",
            r->ico_lift_lo.num, r->ico_lift_lo.den);
    fprintf(fp, "      \"sigma_min_sq_bracket\": [\n");
    fprintf(fp, "        \"%" PRId64 "/%" PRId64 "\",\n", r->mu_ico_lo.num, r->mu_ico_lo.den);
    fprintf(fp, "        \"%" PRId64 "/%" PRId64 "\"\n", r->mu_ico_hi.num, r->mu_ico_hi.den);
    fprintf(fp, "      ],\n");
    fprintf(fp, "      \"triples_neg_det\": %d,\n", r->ico_neg_triples);
    fprintf(fp, "      \"triples_pos_det\": %d,\n", r->ico_pos_triples);
    fprintf(fp, "      \"triples_total\": %d\n", r->ico_triples_total);
    fprintf(fp, "    },\n");
    fprintf(fp, "    \"sharp_pentagram_6x3\": {\n");
    fprintf(fp, "      \"attainment_root_residual\": [\n");
    fprintf(fp, "        %" PRId64 ",\n        %" PRId64 ",\n        %" PRId64 ",\n        %" PRId64 "\n",
            r->eval_att_res.c[0], r->eval_att_res.c[1], r->eval_att_res.c[2], r->eval_att_res.c[3]);
    fprintf(fp, "      ],\n");
    fprintf(fp, "      \"lift_over_one_sixth_lower\": \"%" PRId64 "/%" PRId64 "\",\n",
            r->sharp_lift_lo.num, r->sharp_lift_lo.den);
    fprintf(fp, "      \"paired_4x4_block_det\": %" PRId64 ",\n", r->paired_4x4_det);
    fprintf(fp, "      \"pythagorean_sum_4c2_4r2\": %" PRId64 ",\n", r->pyth_pent_sum);
    fprintf(fp, "      \"sigma_min_sq_floor_bracket\": [\n");
    fprintf(fp, "        \"%" PRId64 "/%" PRId64 "\",\n", r->mu_sharp_lo.num, r->mu_sharp_lo.den);
    fprintf(fp, "        \"%" PRId64 "/%" PRId64 "\"\n", r->mu_sharp_hi.num, r->mu_sharp_hi.den);
    fprintf(fp, "      ],\n");
    fprintf(fp, "      \"sin_pi_over_5_bracket\": [\n");
    fprintf(fp, "        \"%" PRId64 "/%" PRId64 "\",\n", r->a_lo_f.num, r->a_lo_f.den);
    fprintf(fp, "        \"%" PRId64 "/%" PRId64 "\"\n", r->a_hi_f.num, r->a_hi_f.den);
    fprintf(fp, "      ],\n");
    fprintf(fp, "      \"sqrt5_sq\": %" PRId64 ",\n", r->sqrt5_sq);
    fprintf(fp, "      \"zalpha_minpoly_residual\": [\n");
    fprintf(fp, "        %" PRId64 ",\n        %" PRId64 ",\n        %" PRId64 ",\n        %" PRId64 "\n",
            r->zalpha_minpoly_res.c[0], r->zalpha_minpoly_res.c[1],
            r->zalpha_minpoly_res.c[2], r->zalpha_minpoly_res.c[3]);
    fprintf(fp, "      ]\n");
    fprintf(fp, "    }\n");
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"family_b\": {\n");
    fprintf(fp, "    \"caelis_and_permanent_bridges\": {\n");
    fprintf(fp, "      \"D3_I_I_S\": %" PRId64 ",\n", r->d3_iis);
    fprintf(fp, "      \"D3_I_S_S\": %" PRId64 ",\n", r->d3_iss);
    fprintf(fp, "      \"D3_S_S_S\": %" PRId64 ",\n", r->d3_sss);
    fprintf(fp, "      \"diagonal_permanent_3x3\": %" PRId64 "\n", r->d3_perm);
    fprintf(fp, "    },\n");
    fprintf(fp, "    \"householder_n3_psd_triple\": {\n");
    fprintf(fp, "      \"D3_diag_pinched\": \"%" PRId64 "/%" PRId64 "\",\n",
            r->D3_diag_q.num, r->D3_diag_q.den);
    fprintf(fp, "      \"D3_exact\": \"%" PRId64 "/%" PRId64 "\",\n",
            r->D3_q.num, r->D3_q.den);
    fprintf(fp, "      \"V_plus_var_sum\": \"%" PRId64 "/%" PRId64 "\",\n",
            r->v_plus_var_q.num, r->v_plus_var_q.den);
    fprintf(fp, "      \"bapat_gurvits_lhs_D3_times_1_minus_V_over_50\": \"%" PRId64 "/%" PRId64 "\",\n",
            r->bg_lhs_q.num, r->bg_lhs_q.den);
    fprintf(fp, "      \"denominator\": %" PRId64 ",\n", r->denom);
    fprintf(fp, "      \"frobenius_deviation_V\": \"%" PRId64 "/%" PRId64 "\",\n",
            r->V_q.num, r->V_q.den);
    fprintf(fp, "      \"gl3_congruence_det_sq\": %" PRId64 ",\n", r->gl3_det_sq);
    fprintf(fp, "      \"gl3_congruence_scaled_D3_18\": %" PRId64 ",\n", r->D3_cong);
    fprintf(fp, "      \"pairwise_commutator_frob_sq\": [\n");
    fprintf(fp, "        %" PRId64 ",\n        %" PRId64 ",\n        %" PRId64 "\n",
            r->comm_sq[0], r->comm_sq[1], r->comm_sq[2]);
    fprintf(fp, "      ],\n");
    fprintf(fp, "      \"pooled_caelis_6_det\": \"%" PRId64 "/%" PRId64 "\",\n",
            r->pooled_caelis_q.num, r->pooled_caelis_q.den);
    fprintf(fp, "      \"variance_sum\": \"%" PRId64 "/%" PRId64 "\"\n",
            r->var_sum_q.num, r->var_sum_q.den);
    fprintf(fp, "    },\n");
    fprintf(fp, "    \"noncommuting_n2_blowup\": {\n");
    fprintf(fp, "      \"gl2_congruence_det_sq\": %" PRId64 ",\n", r->gl2_det_sq);
    fprintf(fp, "      \"headline_D2\": \"%" PRId64 "/%" PRId64 "\",\n",
            r->headline_D2.num, r->headline_D2.den);
    fprintf(fp, "      \"headline_eps\": \"%" PRId64 "/%" PRId64 "\",\n",
            r->headline_eps.num, r->headline_eps.den);
    fprintf(fp, "      \"headline_gap\": \"%" PRId64 "/%" PRId64 "\",\n",
            r->headline_gap.num, r->headline_gap.den);
    fprintf(fp, "      \"headline_ratio\": \"%" PRId64 "/%" PRId64 "\",\n",
            r->headline_ratio.num, r->headline_ratio.den);
    fprintf(fp, "      \"headline_two_exp_M\": \"%" PRId64 "/%" PRId64 "\",\n",
            r->headline_two_exp_M.num, r->headline_two_exp_M.den);
    fprintf(fp, "      \"parametric_sweep\": [\n");
    for (int i = 0; i < 6; ++i) {
        fprintf(fp, "        {\n");
        fprintf(fp, "          \"D2\": \"%" PRId64 "/%" PRId64 "\",\n",
                r->sweep_D2[i].num, r->sweep_D2[i].den);
        fprintf(fp, "          \"eps\": \"%" PRId64 "/%" PRId64 "\",\n",
                r->sweep_eps[i].num, r->sweep_eps[i].den);
        fprintf(fp, "          \"gap\": \"%" PRId64 "/%" PRId64 "\",\n",
                r->sweep_gap[i].num, r->sweep_gap[i].den);
        fprintf(fp, "          \"k\": %d,\n", r->sweep_k[i]);
        fprintf(fp, "          \"ratio\": \"%" PRId64 "/%" PRId64 "\",\n",
                r->sweep_ratio[i].num, r->sweep_ratio[i].den);
        fprintf(fp, "          \"two_exp_M\": \"%" PRId64 "/%" PRId64 "\"\n",
                r->sweep_two_exp_M[i].num, r->sweep_two_exp_M[i].den);
        fprintf(fp, "        }%s\n", (i == 5) ? "" : ",");
    }
    fprintf(fp, "      ]\n");
    fprintf(fp, "    }\n");
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"schema\": \"hollow_involution_mixed_discriminant_cert_v1\"\n");
    fprintf(fp, "}\n");
    if (ferror(fp) || fflush(fp) != 0) {
        die("failed to write canonical certificate JSON");
    }
}

int main(int argc, char **argv) {
    int bench_iters = 1;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--bench") == 0 && i + 1 < argc) {
            const char *arg = argv[++i];
            errno = 0;
            char *end = NULL;
            long parsed = strtol(arg, &end, 10);
            if (errno != 0 || end == arg || *end != '\0' || parsed < 1L || parsed > (long)INT_MAX) {
                fprintf(stderr, "Invalid --bench iteration count: %s\n", arg);
                return 2;
            }
            bench_iters = (int)parsed;
        } else if (strcmp(argv[i], "--json") == 0) {
            /* default behavior emits canonical JSON */
        } else {
            fprintf(stderr, "Usage: %s [--json] [--bench N]\n", argv[0]);
            return 2;
        }
    }

    CertResults res;
    memset(&res, 0, sizeof(res));
    for (int iter = 0; iter < bench_iters; ++iter) {
        verify_all(&res);
    }
    if (bench_iters > 1) {
        fprintf(stderr, "C11_BENCH_OK iters=%d\n", bench_iters);
    }
    emit_json(stdout, &res);
    return 0;
}
