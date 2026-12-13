/* Standalone exact checker. Read one certificate on stdin. */
#include "common.h"
#include "box.h"

enum { N = 6 };

/* Laplace expansion of det(tI-A). Each subset stores the polynomial
   for those columns and the matching number of bottom rows, low term first.
   The empty determinant is one. Smaller subsets are always computed first. */
static void characteristic(int n, C a[N][N], Q coeff[N + 1]) {
    C minor[1 << N][N + 1];
    minor[0][0] = (C){ONE, ZERO};
    int all = (1 << n) - 1;
    for (int mask = 1; mask <= all; ++mask) {
        int d = __builtin_popcount((unsigned)mask);
        int row = n - d;
        C *p = minor[mask];
        for (int k = 0; k <= d; ++k) p[k] = CZERO;
        bool plus = true;
        for (int j = 0; j < n; ++j) {
            if (!(mask & (1 << j))) continue;
            C *sub = minor[mask ^ (1 << j)];
            for (int k = 0; k < d; ++k) {
                C z = cmul(a[row][j], sub[k]);
                p[k] = plus ? csub(p[k], z) : cadd(p[k], z);
                if (row == j) {
                    p[k + 1] = plus ? cadd(p[k + 1], sub[k]) : csub(p[k + 1], sub[k]);
                }
            }
            plus = !plus;
        }
    }
    for (int j = 0; j <= n; ++j) {
        C z = minor[all][n - j];
        require(!z.im.n);
        coeff[j] = z.re;
    }
    require(qeq(coeff[0], ONE));
}

static void newton(int n, const Q *c, Q *m) {
    m[0] = q(n);
    for (int j = 1; j <= 2 * n; ++j) {
        Q total = j <= n ? qmul(q(j), c[j]) : ZERO;
        for (int h = 1; h < j && h <= n; ++h)
            total = qadd(total, qmul(c[h], m[j - h]));
        m[j] = qneg(total);
    }
}

/* A Hermitian characteristic polynomial is real-rooted. Descartes'
   variations on p(t+x) therefore count all roots above x with multiplicity.
   The valuation at t=0 is exactly the mass on the endpoint. */
static int above(int n, const Q *c, Q x, int *at) {
    Q shifted[N + 1];
    shifted[0] = ONE;
    for (int i = 1; i <= n; ++i) {
        shifted[i] = shifted[i - 1];
        for (int j = i - 1; j > 0; --j)
            shifted[j] = qadd(shifted[j - 1], qmul(x, shifted[j]));
        shifted[0] = qadd(c[i], qmul(x, shifted[0]));
    }
    *at = 0;
    while (*at < n && !shifted[*at].n) ++*at;
    int changes = 0;
    bool negative = false;
    for (int j = n - 1; j >= *at; --j) {
        if (!shifted[j].n) continue;
        bool sign = shifted[j].n < 0;
        changes += negative != sign;
        negative = sign;
    }
    return changes;
}

typedef struct {
    int pos, neg, zero;
    Q det, gain;
} Inertia;

enum Weight { UNIT, SQUARE, WINDOW };

/* Laplace expansion on the principal submatrix indexed by mask. Each
   subset uses the first popcount(active) selected rows. With at most
   seven rows this avoids multiplying large rational elimination pivots. */
static Q principal(Q g[N + 1][N + 1], int mask) {
    int cols[N + 1], n = 0;
    for (int i = 0; i <= N; ++i)
        if (mask & (1 << i)) cols[n++] = i;
    Q minors[1 << (N + 1)];
    minors[0] = ONE;
    for (int active = 1; active < (1 << n); ++active) {
        int row = cols[__builtin_popcount((unsigned)active) - 1];
        Q det = ZERO;
        bool add = true;
        for (int i = n - 1; i >= 0; --i) {
            if (!(active & (1 << i))) continue;
            Q term = qmul(g[row][cols[i]], minors[active ^ (1 << i)]);
            det = add ? qadd(det, term) : qsub(det, term);
            add = !add;
        }
        minors[active] = det;
    }
    return minors[(1 << n) - 1];
}

/* Build the Hermite form weighted by 1, t^2, or (t-a)(b-t). */
static Inertia hermite(int k, const Q *m, enum Weight w, Q a, Q b) {
    Q g[N + 1][N + 1];
    Q linear = ZERO, constant = ZERO;
    if (w == WINDOW) {
        linear = qadd(a, b);
        constant = qneg(qmul(a, b));
    }
    for (int i = 0; i < k; ++i) {
        for (int j = 0; j < k; ++j) {
            int h = i + j;
            if (w == UNIT) g[i][j] = m[h];
            else if (w == SQUARE) g[i][j] = m[h + 2];
            else g[i][j] = qsub(qadd(qmul(linear, m[h + 1]),
                                    qmul(constant, m[h])), m[h + 2]);
        }
    }
    /* Change t^i to t^i - h*t^(i-2), descending in i. Choose an
       integer near the least-squares coefficient for the unweighted
       spectral measure. This unitriangular congruence shrinks the high
       powers in the window form without introducing denominators. */
    if (w == WINDOW) {
        for (int i = k - 1; i >= 2; --i) {
            Q u = m[2 * i - 2], v = m[2 * i - 4];
            if (u.d != 1 || v.d != 1 || !v.n) continue;
            Q h = {u.n / v.n, 1};
            for (int j = 0; j < k; ++j)
                g[i][j] = qsub(g[i][j], qmul(h, g[i-2][j]));
            for (int j = 0; j < k; ++j)
                g[j][i] = qsub(g[j][i], qmul(h, g[j][i-2]));
        }
    }
    Q e[N + 1];
    for (int j = 0; j <= N; ++j) e[j] = ZERO;
    for (int mask = 1; mask < (1 << k); ++mask) {
        int d = __builtin_popcount((unsigned)mask);
        e[d] = qadd(e[d], principal(g, mask));
    }
    /* Descartes is exact for these real-rooted forms. The coefficient
       of t^(k-d) is (-1)^d times the sum of principal d-minors. */
    Inertia r = {0, 0, k, e[k], ZERO};
    bool previous = false;
    for (int d = 1; d <= k; ++d) {
        if (!e[d].n) continue;
        bool negative = (e[d].n < 0) != (d % 2 != 0);
        r.pos += negative != previous;
        r.zero = k - d;
        previous = negative;
    }
    r.neg = k - r.pos - r.zero;
    require(w == WINDOW || r.neg == 0);
    if (w == SQUARE && r.pos) {
        /* On the leading r.pos columns the weighted Vandermonde matrix
           has full rank. Border this Gram block by v=(m_1,...,m_r)
           and a zero corner. The Schur formula gives -det(G) v' G^-1 v. */
        int mask = (1 << r.pos) - 1;
        Q det = principal(g, mask);
        require(det.n > 0);
        for (int j = 0; j < r.pos; ++j)
            g[j][k] = g[k][j] = m[j + 1];
        g[k][k] = ZERO;
        r.gain = qdiv(qneg(principal(g, mask | (1 << k))), det);
    }
    return r;
}

static void expect_inertia(Inertia r) {
    expect_q(q(r.pos));
    expect_q(q(r.neg));
    expect_q(q(r.zero));
}

static void check_spectrum(void) {
    int n = read_int(1, N);
    int k = read_int(1, n);
    Q a = read_q();
    Q b = read_q();
    require(qcmp(a, b) < 0);
    C matrix[N][N];
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            matrix[i][j] = read_c();
            if (j <= i) require(ceq(matrix[i][j], cconj(matrix[j][i])));
        }
    }

    Q c[N + 1], m[2 * N + 1];
    characteristic(n, matrix, c);
    for (int i = 1; i <= n; ++i) expect_q(c[i]);
    newton(n, c, m);
    for (int i = 1; i <= 2 * k; ++i) expect_q(m[i]);

    Inertia h = hermite(k, m, UNIT, a, b);
    Inertia x2 = hermite(k, m, SQUARE, a, b);
    Inertia window = hermite(k, m, WINDOW, a, b);
    expect_inertia(h);
    expect_inertia(x2);
    expect_inertia(window);
    if (k < n) {
        window = hermite(n, m, WINDOW, a, b);
        h = hermite(n, m, UNIT, a, b);
    }
    int left, right;
    int beyond_a = above(n, c, a, &left);
    int beyond_b = above(n, c, b, &right);
    int inside = beyond_a - beyond_b - right;
    require(inside >= window.pos && (!inside || window.pos > 0));
    expect_q(q(window.pos));
    expect_q(q(inside));
    expect_q(q(left));
    expect_q(q(right));

    Q mean = qdiv(m[1], q(n));
    Q variance = qsub(qdiv(m[2], q(n)), qmul(mean, mean));
    require(variance.n >= 0);
    expect_q(m[2].n ? qmul(m[1], qdiv(m[1], m[2])) : ZERO);
    expect_q(x2.gain);
    expect_q(variance);
    expect_q(n == 1 ? ZERO : qmul(variance, qdiv(q(n * n), q(n * n / 4))));
    expect_q(qmul(variance, q(2 * n)));
    expect_q(h.det);
}

int main(void) {
    load_record();
    const char *kind = token();
    if (!strcmp(kind, "S")) check_spectrum();
    else if (!strcmp(kind, "B")) check_box();
    else reject();
    require(!cursor);
    puts("OK");
    return 0;
}
