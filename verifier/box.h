/* Continuous Schur certificates for polynomial Hermitian matrices. */
#ifndef SPECTRAL_BOX_H
#define SPECTRAL_BOX_H

enum { BOX_N = 4, BOX_WIDTH = 2 * BOX_N + 1 };
typedef struct { C v[3][3]; } BoxEntry;
typedef struct { C v[BOX_WIDTH][BOX_WIDTH]; } BoxMinor;

static void box_read_entry(BoxEntry *entry, int m) {
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j)
            entry->v[i][j] = CZERO;

    int count = read_int(0, m == 1 ? 3 : 9);
    int last = -1;
    for (int t = 0; t < count; ++t) {
        int i = read_int(0, 2);
        int j = m == 1 ? 0 : read_int(0, 2);
        require(3 * i + j > last);
        last = 3 * i + j;
        C z = read_c();
        require(!ceq(z, CZERO));
        entry->v[i][j] = z;
    }
}

/* The input minor has degree at most limit per variable. Multiplication
   by one matrix entry increases each degree by at most two. */
static void box_accumulate(BoxMinor *out, const BoxMinor *prev,
                           const BoxEntry *entry, int limit, bool minus) {
    for (int u = 0; u <= 2; ++u)
        for (int v = 0; v <= 2; ++v) {
            C z = entry->v[u][v];
            if (ceq(z, CZERO))
                continue;
            for (int i = 0; i <= limit; ++i)
                for (int j = 0; j <= limit; ++j) {
                    C w = prev->v[i][j];
                    if (ceq(w, CZERO))
                        continue;
                    C *dst = &out->v[i + u][j + v];
                    C term = cmul(z, w);
                    *dst = minus ? csub(*dst, term) : cadd(*dst, term);
                }
        }
}

/* D[mask] uses the first popcount(mask) rows and the selected columns.
   Expand along its last row, alternating from the rightmost column. */
static void box_minors(int n, const BoxEntry a[][BOX_N], BoxMinor *d) {
    for (int mask = 0; mask < (1 << n); ++mask) {
        int k = 0;
        for (int bits = mask; bits; bits >>= 1)
            k += bits & 1;
        for (int i = 0; i <= 2 * k; ++i)
            for (int j = 0; j <= 2 * k; ++j)
                d[mask].v[i][j] = CZERO;
        if (!mask) {
            d[0].v[0][0].re = ONE;
            continue;
        }

        bool minus = false;
        for (int col = n - 1; col >= 0; --col) {
            if (!(mask & (1 << col)))
                continue;
            const BoxMinor *prev = &d[mask ^ (1 << col)];
            box_accumulate(&d[mask], prev, &a[k - 1][col], 2 * (k - 1), minus);
            minus = !minus;
        }
    }
}

/* Horner step c + x f, with x = (1-t) lo + t hi. Multiplying the
   degree d-1 Bernstein basis by (1-t) or t gives the two weights. */
static void box_bernstein(const Q *power, Q *beta, int degree, Q lo, Q hi) {
    beta[0] = power[degree];
    for (int d = 1; d <= degree; ++d)
        for (int i = d; i >= 0; --i) {
            Q value = power[degree - d];
            if (i < d)
                value = qadd(value, qmul(qdiv(q(d - i), q(d)), qmul(lo, beta[i])));
            if (i > 0)
                value = qadd(value, qmul(qdiv(q(i), q(d)), qmul(hi, beta[i - 1])));
            beta[i] = value;
        }
}

static int box_sign(const BoxMinor *det, int k, const Q *lo, const Q *hi,
                    bool divide, Q wall) {
    Q power[BOX_WIDTH][BOX_WIDTH], slice[BOX_WIDTH], beta[BOX_WIDTH];
    int dx = 0, dy = 0;
    for (int j = 0; j <= 2 * k; ++j) {
        Q carry = ZERO;
        for (int i = 2 * k; i >= 0; --i) {
            C z = det->v[i][j];
            require(z.im.n == 0);
            /* Divide by x - wall over the polynomial ring in y.
               A zero remainder is required coefficient by coefficient. */
            power[i][j] = divide ? carry : z.re;
            if (divide)
                carry = qadd(z.re, qmul(wall, carry));
            if (power[i][j].n != 0) {
                if (i > dx)
                    dx = i;
                if (j > dy)
                    dy = j;
            }
        }
        require(carry.n == 0);
    }
    for (int j = 0; j <= dy; ++j) {
        for (int i = 0; i <= dx; ++i)
            slice[i] = power[i][j];
        box_bernstein(slice, beta, dx, lo[0], hi[0]);
        for (int i = 0; i <= dx; ++i)
            power[i][j] = beta[i];
    }
    Q min = ZERO, max = ZERO;
    for (int i = 0; i <= dx; ++i) {
        box_bernstein(power[i], beta, dy, lo[1], hi[1]);
        for (int j = 0; j <= dy; ++j) {
            if ((i == 0 && j == 0) || qcmp(beta[j], min) < 0)
                min = beta[j];
            if ((i == 0 && j == 0) || qcmp(beta[j], max) > 0)
                max = beta[j];
        }
    }
    expect_q(min);
    expect_q(max);
    require(min.n > 0 || max.n < 0);
    return min.n > 0 ? 1 : -1;
}

static void box_inertia(int n, int positive, int nullity) {
    expect_q(q(positive));
    expect_q(q(n - positive - nullity));
    expect_q(q(nullity));
}

static void check_box(void) {
    int n = read_int(2, BOX_N);
    int m = read_int(1, 2);
    int crossing = read_int(0, 1);
    Q wall = read_q();
    Q lo[2] = {ZERO, ZERO}, hi[2] = {ZERO, ZERO};
    for (int i = 0; i < m; ++i) {
        lo[i] = read_q();
        hi[i] = read_q();
        require(qcmp(lo[i], hi[i]) < 0);
    }
    if (crossing)
        require(qcmp(lo[0], wall) <= 0 && qcmp(wall, hi[0]) <= 0);
    else
        require(wall.n == 0);

    BoxEntry a[BOX_N][BOX_N];
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) {
            box_read_entry(&a[i][j], m);
            if (j <= i)
                for (int u = 0; u <= 2; ++u)
                    for (int v = 0; v <= 2; ++v)
                        require(ceq(a[i][j].v[u][v], cconj(a[j][i].v[u][v])));
        }

    BoxMinor d[1 << BOX_N];
    box_minors(n, a, d);
    int positive = 0, previous = 1;
    for (int k = 1; k <= n; ++k) {
        bool divide = crossing && k == n;
        int sign = box_sign(&d[(1 << k) - 1], k, lo, hi, divide, wall);
        /* Pivot k is the ratio of consecutive leading determinants.
           A factored final pivot changes sign from left to right. */
        if (divide) {
            box_inertia(n, positive + (sign != previous), 0);
            box_inertia(n, positive, 1);
        }
        positive += sign == previous;
        previous = sign;
    }
    box_inertia(n, positive, 0);
}

#endif
