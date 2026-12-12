/* Checked arithmetic and the canonical, one-record input grammar. */
#ifndef SPECTRAL_COMMON_H
#define SPECTRAL_COMMON_H

#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef __int128 I;
typedef struct { I n, d; } Q;
typedef struct { Q re, im; } C;
static const Q ZERO = {0, 1}, ONE = {1, 1};
static const C CZERO = {{0, 1}, {0, 1}};

static _Noreturn void reject(void) {
    exit(1);
}

static void require(bool condition) {
    if (!condition) reject();
}

/* Keep magnitudes <= 2^127 - 1, including for negative intermediates.
   This makes absolute value, negation and division by positive gcds safe. */
static I bounded(I x) {
    I opposite;
    require(!__builtin_sub_overflow((I)0, x, &opposite));
    return x;
}

static I product(I a, I b) {
    I r;
    require(!__builtin_mul_overflow(a, b, &r));
    return bounded(r);
}

static I sum(I a, I b) {
    I r;
    require(!__builtin_add_overflow(a, b, &r));
    return bounded(r);
}

static I gcd(I a, I b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b) {
        I r = a % b;
        a = b;
        b = r;
    }
    return a;
}

static Q q(int n) { return (Q){n, 1}; }
static Q qneg(Q x) { return (Q){-x.n, x.d}; }
static bool qeq(Q a, Q b) { return a.n == b.n && a.d == b.d; }

/* Euclidean comparison avoids cross products at the range limit. */
static int qcmp(Q a, Q b) {
    if ((a.n < 0) != (b.n < 0)) return a.n < 0 ? -1 : 1;
    int order = a.n < 0 ? -1 : 1;
    if (order < 0) {
        a = qneg(a);
        b = qneg(b);
    }
    for (;;) {
        I u = a.n / a.d, v = b.n / b.d;
        if (u != v) return u < v ? -order : order;
        I r = a.n % a.d, s = b.n % b.d;
        if (!r || !s) return order * ((r != 0) - (s != 0));
        a = (Q){a.d, r};
        b = (Q){b.d, s};
        order = -order;
    }
}

static Q qadd(Q a, Q b) {
    if (!a.n) return b;
    if (!b.n) return a;
    I g = gcd(a.d, b.d);
    I n = sum(product(a.n, b.d / g), product(b.n, a.d / g));
    I h = gcd(n, g);
    return (Q){n / h, product(a.d / g, b.d / h)};
}

static Q qsub(Q a, Q b) { return qadd(a, qneg(b)); }

static Q qmul(Q a, Q b) {
    if (!a.n || !b.n) return ZERO;
    I g = gcd(a.n, b.d), h = gcd(b.n, a.d);
    return (Q){product(a.n / g, b.n / h), product(a.d / h, b.d / g)};
}

static Q qdiv(Q a, Q b) {
    require(b.n != 0);
    return qmul(a, b.n < 0 ? (Q){-b.d, -b.n} : (Q){b.d, b.n});
}

static C cadd(C a, C b) { return (C){qadd(a.re, b.re), qadd(a.im, b.im)}; }
static C csub(C a, C b) { return (C){qsub(a.re, b.re), qsub(a.im, b.im)}; }
static C cconj(C a) { return (C){a.re, qneg(a.im)}; }
static bool ceq(C a, C b) { return qeq(a.re, b.re) && qeq(a.im, b.im); }

static C cmul(C a, C b) {
    return (C){qsub(qmul(a.re, b.re), qmul(a.im, b.im)),
               qadd(qmul(a.re, b.im), qmul(a.im, b.re))};
}

enum { MAX_BYTES = 65536 };
static char record[MAX_BYTES + 1], *cursor;

static void load_record(void) {
    size_t len = fread(record, 1, sizeof record, stdin);
    require(len >= 2 && len <= MAX_BYTES && feof(stdin) && !ferror(stdin));
    require(record[len - 1] == '\n' && !memchr(record, '\0', len));
    record[len - 1] = '\0';
    cursor = record;
}

static const char *token(void) {
    require(cursor && *cursor && *cursor != ' ');
    char *s = cursor;
    cursor = strchr(s, ' ');
    if (cursor) *cursor++ = '\0';
    return s;
}

static inline void expect(const char *text) {
    require(!strcmp(token(), text));
}

static I decimal(const char **start) {
    const char *s = *start;
    I v = 0;
    while (*s >= '0' && *s <= '9') {
        v = sum(product(v, 10), *s - '0');
        ++s;
    }
    require(s > *start && (**start != '0' || s == *start + 1));
    *start = s;
    return v;
}

static Q read_q(void) {
    const char *s = token();
    bool negative = *s == '-';
    if (negative) ++s;
    I n = decimal(&s), d = 1;
    if (negative) {
        require(n > 0);
        n = -n;
    }
    if (*s == '/') {
        ++s;
        d = decimal(&s);
        require(d > 1 && gcd(n, d) == 1);
    }
    require(!*s);
    return (Q){n, d};
}

static C read_c(void) {
    Q re = read_q();
    return (C){re, read_q()};
}

static int read_int(int lo, int hi) {
    Q x = read_q();
    require(x.d == 1 && x.n >= lo && x.n <= hi);
    return (int)x.n;
}

static void expect_q(Q value) { require(qeq(read_q(), value)); }

#endif
