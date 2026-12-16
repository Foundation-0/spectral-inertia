/*
 * Independent strict C11 verifier for the complex-curl Schur-Cohn collapse
 * and discrete-time Lyapunov Sylvester-inertia certificate.
 *
 * Zero external dependencies. Overflow-checked __int128 exact rational
 * arithmetic, FIPS 180-4 SHA-256, strict recursive-descent JSON reader,
 * volatile IEEE-754 binary64 negative control, and adversarial mutant replay.
 */

#define _POSIX_C_SOURCE 200809L

#include <ctype.h>
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

__extension__ typedef __int128 i128;
__extension__ typedef unsigned __int128 u128;

#define I128_MAX_U ((((u128)1) << 127) - (u128)1)
#define JSON_MAX_DEPTH 64
#define MAX_ERR_LEN 256
#define MAX_REPORT_CAP 16384

/* =========================================================================
 * Overflow-checked 128-bit integer and exact canonical rational arithmetic
 * ========================================================================= */

static bool i128_abs_u(i128 x, u128 *out) {
    if (x >= 0) {
        *out = (u128)x;
        return true;
    }
    /* Reject INT128_MIN to keep symmetric negation bounds clean. */
    u128 ux = (u128)x;
    u128 neg = (~ux) + (u128)1;
    if (neg > I128_MAX_U) {
        return false;
    }
    *out = neg;
    return true;
}

static bool i128_from_signed_u(bool neg, u128 mag, i128 *out) {
    if (mag > I128_MAX_U) {
        return false;
    }
    if (neg) {
        *out = -(i128)mag;
    } else {
        *out = (i128)mag;
    }
    return true;
}

static bool i128_add(i128 a, i128 b, i128 *out) {
    u128 ua = 0, ub = 0;
    if (!i128_abs_u(a, &ua) || !i128_abs_u(b, &ub)) {
        return false;
    }
    bool na = (a < 0);
    bool nb = (b < 0);
    if (na == nb) {
        if (ua > I128_MAX_U - ub) {
            return false;
        }
        return i128_from_signed_u(na, ua + ub, out);
    }
    if (ua >= ub) {
        return i128_from_signed_u(na && (ua != ub), ua - ub, out);
    }
    return i128_from_signed_u(nb, ub - ua, out);
}

static bool i128_neg(i128 a, i128 *out) {
    u128 ua = 0;
    if (!i128_abs_u(a, &ua)) {
        return false;
    }
    return i128_from_signed_u(a > 0, ua, out);
}

static bool i128_mul(i128 a, i128 b, i128 *out) {
    if (a == 0 || b == 0) {
        *out = 0;
        return true;
    }
    u128 ua = 0, ub = 0;
    if (!i128_abs_u(a, &ua) || !i128_abs_u(b, &ub)) {
        return false;
    }
    if (ua > I128_MAX_U / ub) {
        return false;
    }
    bool neg = ((a < 0) != (b < 0));
    return i128_from_signed_u(neg, ua * ub, out);
}

static u128 u128_gcd(u128 a, u128 b) {
    while (b != 0) {
        u128 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

/* Exact 256-bit unsigned product (hi, lo) = a * b for overflow-free rat_cmp. */
static void mul_u128_to_u256(u128 a, u128 b, u128 *hi_out, u128 *lo_out) {
    u128 a_lo = (uint64_t)a;
    u128 a_hi = a >> 64;
    u128 b_lo = (uint64_t)b;
    u128 b_hi = b >> 64;

    u128 p0 = a_lo * b_lo;
    u128 p1 = a_lo * b_hi;
    u128 p2 = a_hi * b_lo;
    u128 p3 = a_hi * b_hi;

    u128 mid = (p0 >> 64) + (uint64_t)p1 + (uint64_t)p2;
    u128 lo = (p0 & (((u128)1 << 64) - 1)) | (mid << 64);
    u128 hi = p3 + (p1 >> 64) + (p2 >> 64) + (mid >> 64);
    *hi_out = hi;
    *lo_out = lo;
}

typedef struct {
    i128 num;
    i128 den;
} Rat;

static Rat rat_from_i64(int64_t n) {
    Rat r;
    r.num = (i128)n;
    r.den = 1;
    return r;
}

static bool rat_make(i128 n, i128 d, Rat *out) {
    if (d == 0) {
        return false;
    }
    if (n == 0) {
        out->num = 0;
        out->den = 1;
        return true;
    }
    u128 un = 0, ud = 0;
    if (!i128_abs_u(n, &un) || !i128_abs_u(d, &ud)) {
        return false;
    }
    bool neg = ((n < 0) != (d < 0));
    u128 g = u128_gcd(un, ud);
    un /= g;
    ud /= g;
    i128 sn = 0, sd = 0;
    if (!i128_from_signed_u(neg, un, &sn) || !i128_from_signed_u(false, ud, &sd)) {
        return false;
    }
    out->num = sn;
    out->den = sd;
    return true;
}

static bool rat_add(Rat a, Rat b, Rat *out) {
    u128 g = u128_gcd((u128)a.den, (u128)b.den);
    i128 da = (i128)((u128)a.den / g);
    i128 db = (i128)((u128)b.den / g);
    i128 t1 = 0, t2 = 0, num = 0;
    if (!i128_mul(a.num, db, &t1) || !i128_mul(b.num, da, &t2) || !i128_add(t1, t2, &num)) {
        return false;
    }
    if (num == 0) {
        out->num = 0;
        out->den = 1;
        return true;
    }
    u128 un = 0;
    if (!i128_abs_u(num, &un)) {
        return false;
    }
    u128 g2 = u128_gcd(un, g);
    i128 red_num = num / (i128)g2;
    i128 den_part = (i128)((u128)b.den / g2);
    i128 den = 0;
    if (!i128_mul(da, den_part, &den)) {
        return false;
    }
    out->num = red_num;
    out->den = den;
    return true;
}

static bool rat_sub(Rat a, Rat b, Rat *out) {
    i128 nb = 0;
    if (!i128_neg(b.num, &nb)) {
        return false;
    }
    Rat neg_b = { nb, b.den };
    return rat_add(a, neg_b, out);
}

static bool rat_mul(Rat a, Rat b, Rat *out) {
    if (a.num == 0 || b.num == 0) {
        out->num = 0;
        out->den = 1;
        return true;
    }
    u128 ua = 0, ub = 0;
    if (!i128_abs_u(a.num, &ua) || !i128_abs_u(b.num, &ub)) {
        return false;
    }
    u128 g1 = u128_gcd(ua, (u128)b.den);
    u128 g2 = u128_gcd(ub, (u128)a.den);
    i128 na = (i128)(ua / g1);
    i128 nb = (i128)(ub / g2);
    i128 da = (i128)((u128)a.den / g2);
    i128 db = (i128)((u128)b.den / g1);
    i128 num_mag = 0, den = 0;
    if (!i128_mul(na, nb, &num_mag) || !i128_mul(da, db, &den)) {
        return false;
    }
    bool neg = ((a.num < 0) != (b.num < 0));
    i128 num = 0;
    if (!i128_from_signed_u(neg, (u128)num_mag, &num)) {
        return false;
    }
    out->num = num;
    out->den = den;
    return true;
}

static bool rat_div(Rat a, Rat b, Rat *out) {
    if (b.num == 0) {
        return false;
    }
    Rat inv;
    if (!rat_make(b.den, b.num, &inv)) {
        return false;
    }
    return rat_mul(a, inv, out);
}

static bool rat_eq(Rat a, Rat b) {
    return a.num == b.num && a.den == b.den;
}

static int rat_cmp(Rat a, Rat b) {
    if (a.num == b.num && a.den == b.den) {
        return 0;
    }
    if (a.num < 0 && b.num >= 0) {
        return -1;
    }
    if (a.num >= 0 && b.num < 0) {
        return 1;
    }
    if (a.num == 0) {
        return (b.num > 0) ? -1 : 1;
    }
    if (b.num == 0) {
        return (a.num > 0) ? 1 : -1;
    }
    u128 ua = (a.num < 0) ? (u128)(-a.num) : (u128)a.num;
    u128 ub = (b.num < 0) ? (u128)(-b.num) : (u128)b.num;
    u128 l_hi = 0, l_lo = 0, r_hi = 0, r_lo = 0;
    mul_u128_to_u256(ua, (u128)b.den, &l_hi, &l_lo);
    mul_u128_to_u256(ub, (u128)a.den, &r_hi, &r_lo);
    int mag_cmp = 0;
    if (l_hi < r_hi || (l_hi == r_hi && l_lo < r_lo)) {
        mag_cmp = -1;
    } else if (l_hi > r_hi || l_lo > r_lo) {
        mag_cmp = 1;
    }
    return (a.num < 0) ? -mag_cmp : mag_cmp;
}

static bool rat_is_pos(Rat a) {
    return a.num > 0;
}

static bool rat_is_neg(Rat a) {
    return a.num < 0;
}

static bool rat_is_zero(Rat a) {
    return a.num == 0;
}

static bool u128_to_dec(u128 v, char *buf, size_t cap, size_t *len_out) {
    char tmp[48];
    size_t n = 0;
    if (v == 0) {
        tmp[n++] = '0';
    } else {
        while (v > 0) {
            tmp[n++] = (char)('0' + (int)(v % 10));
            v /= 10;
        }
    }
    if (n + 1 > cap) {
        return false;
    }
    for (size_t i = 0; i < n; i++) {
        buf[i] = tmp[n - 1 - i];
    }
    buf[n] = '\0';
    *len_out = n;
    return true;
}

static bool rat_fmt(Rat r, char *buf, size_t cap) {
    size_t pos = 0;
    u128 un = 0;
    if (!i128_abs_u(r.num, &un)) {
        return false;
    }
    if (r.num < 0) {
        if (pos + 1 >= cap) {
            return false;
        }
        buf[pos++] = '-';
    }
    size_t nlen = 0;
    if (!u128_to_dec(un, buf + pos, cap - pos, &nlen)) {
        return false;
    }
    pos += nlen;
    if (pos + 2 >= cap) {
        return false;
    }
    buf[pos++] = '/';
    size_t dlen = 0;
    if (!u128_to_dec((u128)r.den, buf + pos, cap - pos, &dlen)) {
        return false;
    }
    return true;
}

static bool parse_strict_rat(const char *s, size_t len, Rat *out) {
    if (!s || len == 0) {
        return false;
    }
    size_t i = 0;
    bool neg = false;
    if (s[i] == '-') {
        neg = true;
        i++;
    }
    if (i >= len || !isdigit((unsigned char)s[i])) {
        return false;
    }
    size_t num_start = i;
    if (s[i] == '0') {
        i++;
        if (i < len && isdigit((unsigned char)s[i])) {
            return false; /* leading zero */
        }
        if (neg) {
            return false; /* -0 forbidden */
        }
    } else {
        while (i < len && isdigit((unsigned char)s[i])) {
            i++;
        }
    }
    size_t num_end = i;
    if (i >= len || s[i] != '/') {
        return false;
    }
    i++;
    if (i >= len || !isdigit((unsigned char)s[i]) || s[i] == '0') {
        return false; /* empty, non-digit, zero, or leading-zero denominator */
    }
    size_t den_start = i;
    while (i < len && isdigit((unsigned char)s[i])) {
        i++;
    }
    if (i != len) {
        return false;
    }

    u128 num_u = 0;
    for (size_t k = num_start; k < num_end; k++) {
        u128 d = (u128)(s[k] - '0');
        if (num_u > (I128_MAX_U - d) / 10) {
            return false;
        }
        num_u = num_u * 10 + d;
    }
    u128 den_u = 0;
    for (size_t k = den_start; k < len; k++) {
        u128 d = (u128)(s[k] - '0');
        if (den_u > (I128_MAX_U - d) / 10) {
            return false;
        }
        den_u = den_u * 10 + d;
    }
    if (den_u == 0) {
        return false;
    }
    if (num_u == 0 && den_u != 1) {
        return false;
    }
    if (num_u != 0 && u128_gcd(num_u, den_u) != 1) {
        return false;
    }
    i128 sn = 0, sd = 0;
    if (!i128_from_signed_u(neg, num_u, &sn) || !i128_from_signed_u(false, den_u, &sd)) {
        return false;
    }
    out->num = sn;
    out->den = sd;
    return true;
}

/* =========================================================================
 * Pure C11 FIPS 180-4 SHA-256
 * ========================================================================= */

typedef struct {
    uint32_t state[8];
    uint64_t bitlen;
    uint8_t data[64];
    size_t datalen;
} Sha256Ctx;

static const uint32_t SHA256_K[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
    0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
    0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
    0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
    0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
    0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u,
    0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u,
    0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
    0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

static uint32_t rotr32(uint32_t x, unsigned n) {
    return (x >> n) | (x << (32u - n));
}

static void sha256_transform(Sha256Ctx *ctx, const uint8_t block[64]) {
    uint32_t w[64];
    for (int i = 0; i < 16; i++) {
        w[i] = ((uint32_t)block[i * 4] << 24) |
               ((uint32_t)block[i * 4 + 1] << 16) |
               ((uint32_t)block[i * 4 + 2] << 8) |
               ((uint32_t)block[i * 4 + 3]);
    }
    for (int i = 16; i < 64; i++) {
        uint32_t s0 = rotr32(w[i - 15], 7) ^ rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
        uint32_t s1 = rotr32(w[i - 2], 17) ^ rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = ctx->state[0];
    uint32_t b = ctx->state[1];
    uint32_t c = ctx->state[2];
    uint32_t d = ctx->state[3];
    uint32_t e = ctx->state[4];
    uint32_t f = ctx->state[5];
    uint32_t g = ctx->state[6];
    uint32_t h = ctx->state[7];
    for (int i = 0; i < 64; i++) {
        uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t temp1 = h + S1 + ch + SHA256_K[i] + w[i];
        uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t temp2 = S0 + maj;
        h = g;
        g = f;
        f = e;
        e = d + temp1;
        d = c;
        c = b;
        b = a;
        a = temp1 + temp2;
    }
    ctx->state[0] += a;
    ctx->state[1] += b;
    ctx->state[2] += c;
    ctx->state[3] += d;
    ctx->state[4] += e;
    ctx->state[5] += f;
    ctx->state[6] += g;
    ctx->state[7] += h;
}

static void sha256_init(Sha256Ctx *ctx) {
    ctx->datalen = 0;
    ctx->bitlen = 0;
    ctx->state[0] = 0x6a09e667u;
    ctx->state[1] = 0xbb67ae85u;
    ctx->state[2] = 0x3c6ef372u;
    ctx->state[3] = 0xa54ff53au;
    ctx->state[4] = 0x510e527fu;
    ctx->state[5] = 0x9b05688cu;
    ctx->state[6] = 0x1f83d9abu;
    ctx->state[7] = 0x5be0cd19u;
}

static void sha256_update(Sha256Ctx *ctx, const uint8_t *data, size_t len) {
    for (size_t i = 0; i < len; i++) {
        ctx->data[ctx->datalen++] = data[i];
        if (ctx->datalen == 64) {
            sha256_transform(ctx, ctx->data);
            ctx->bitlen += 512;
            ctx->datalen = 0;
        }
    }
}

static void sha256_update_str(Sha256Ctx *ctx, const char *s) {
    sha256_update(ctx, (const uint8_t *)s, strlen(s));
}

static void sha256_final_hex(Sha256Ctx *ctx, char hex_out[65]) {
    size_t i = ctx->datalen;
    ctx->data[i++] = 0x80u;
    if (i > 56) {
        while (i < 64) {
            ctx->data[i++] = 0x00u;
        }
        sha256_transform(ctx, ctx->data);
        i = 0;
    }
    while (i < 56) {
        ctx->data[i++] = 0x00u;
    }
    ctx->bitlen += (uint64_t)ctx->datalen * 8u;
    for (int b = 7; b >= 0; b--) {
        ctx->data[56 + (7 - b)] = (uint8_t)((ctx->bitlen >> (b * 8)) & 0xffu);
    }
    sha256_transform(ctx, ctx->data);
    static const char HEX[] = "0123456789abcdef";
    for (int s = 0; s < 8; s++) {
        uint32_t v = ctx->state[s];
        for (int n = 0; n < 8; n++) {
            hex_out[s * 8 + n] = HEX[(v >> (28 - n * 4)) & 0xfu];
        }
    }
    hex_out[64] = '\0';
}

/* =========================================================================
 * Strict recursive-descent JSON parser & canonical SHA-256 hasher
 * ========================================================================= */

typedef enum {
    J_NULL = 0,
    J_BOOL,
    J_INT,
    J_STR,
    J_ARR,
    J_OBJ
} JsonType;

typedef struct JsonVal JsonVal;

typedef struct {
    char *key;
    size_t key_len;
    JsonVal *val;
} JsonField;

struct JsonVal {
    JsonType type;
    union {
        bool b;
        int64_t i;
        struct {
            char *ptr;
            size_t len;
        } s;
        struct {
            JsonVal **items;
            size_t len;
            size_t cap;
        } arr;
        struct {
            JsonField *fields;
            size_t len;
            size_t cap;
        } obj;
    } u;
};

static void json_free(JsonVal *v) {
    if (!v) {
        return;
    }
    if (v->type == J_STR) {
        free(v->u.s.ptr);
    } else if (v->type == J_ARR) {
        for (size_t i = 0; i < v->u.arr.len; i++) {
            json_free(v->u.arr.items[i]);
        }
        free(v->u.arr.items);
    } else if (v->type == J_OBJ) {
        for (size_t i = 0; i < v->u.obj.len; i++) {
            free(v->u.obj.fields[i].key);
            json_free(v->u.obj.fields[i].val);
        }
        free(v->u.obj.fields);
    }
    free(v);
}

typedef struct {
    const char *src;
    size_t len;
    size_t pos;
    int depth;
} JsonParser;

static void jp_skip_ws(JsonParser *p) {
    while (p->pos < p->len) {
        char c = p->src[p->pos];
        if (c == ' ' || c == '\t' || c == '\r' || c == '\n') {
            p->pos++;
        } else {
            break;
        }
    }
}

static bool jp_parse_string_raw(JsonParser *p, char **out_ptr, size_t *out_len) {
    if (p->pos >= p->len || p->src[p->pos] != '"') {
        return false;
    }
    p->pos++;
    size_t cap = 32;
    size_t len = 0;
    char *buf = (char *)malloc(cap);
    if (!buf) {
        return false;
    }
    while (p->pos < p->len) {
        unsigned char c = (unsigned char)p->src[p->pos++];
        if (c == '"') {
            buf[len] = '\0';
            *out_ptr = buf;
            *out_len = len;
            return true;
        }
        if (c < 0x20u) {
            free(buf);
            return false;
        }
        char out_c = (char)c;
        if (c == '\\') {
            if (p->pos >= p->len) {
                free(buf);
                return false;
            }
            char esc = p->src[p->pos++];
            switch (esc) {
                case '"': out_c = '"'; break;
                case '\\': out_c = '\\'; break;
                case '/': out_c = '/'; break;
                case 'b': out_c = '\b'; break;
                case 'f': out_c = '\f'; break;
                case 'n': out_c = '\n'; break;
                case 'r': out_c = '\r'; break;
                case 't': out_c = '\t'; break;
                default:
                    free(buf);
                    return false;
            }
        }
        if (len + 2 > cap) {
            cap *= 2;
            char *nbuf = (char *)realloc(buf, cap);
            if (!nbuf) {
                free(buf);
                return false;
            }
            buf = nbuf;
        }
        buf[len++] = out_c;
    }
    free(buf);
    return false;
}

static JsonVal *jp_parse_value(JsonParser *p);

static JsonVal *jp_parse_array(JsonParser *p) {
    if (p->depth >= JSON_MAX_DEPTH) {
        return NULL;
    }
    p->depth++;
    p->pos++; /* '[' */
    JsonVal *v = (JsonVal *)calloc(1, sizeof(JsonVal));
    if (!v) {
        return NULL;
    }
    v->type = J_ARR;
    jp_skip_ws(p);
    if (p->pos < p->len && p->src[p->pos] == ']') {
        p->pos++;
        p->depth--;
        return v;
    }
    for (;;) {
        jp_skip_ws(p);
        JsonVal *elem = jp_parse_value(p);
        if (!elem) {
            json_free(v);
            return NULL;
        }
        if (v->u.arr.len == v->u.arr.cap) {
            size_t ncap = (v->u.arr.cap == 0) ? 8 : v->u.arr.cap * 2;
            JsonVal **ni = (JsonVal **)realloc(v->u.arr.items, ncap * sizeof(JsonVal *));
            if (!ni) {
                json_free(elem);
                json_free(v);
                return NULL;
            }
            v->u.arr.items = ni;
            v->u.arr.cap = ncap;
        }
        v->u.arr.items[v->u.arr.len++] = elem;
        jp_skip_ws(p);
        if (p->pos >= p->len) {
            json_free(v);
            return NULL;
        }
        if (p->src[p->pos] == ']') {
            p->pos++;
            p->depth--;
            return v;
        }
        if (p->src[p->pos] != ',') {
            json_free(v);
            return NULL;
        }
        p->pos++;
    }
}

static JsonVal *jp_parse_object(JsonParser *p) {
    if (p->depth >= JSON_MAX_DEPTH) {
        return NULL;
    }
    p->depth++;
    p->pos++; /* '{' */
    JsonVal *v = (JsonVal *)calloc(1, sizeof(JsonVal));
    if (!v) {
        return NULL;
    }
    v->type = J_OBJ;
    jp_skip_ws(p);
    if (p->pos < p->len && p->src[p->pos] == '}') {
        p->pos++;
        p->depth--;
        return v;
    }
    for (;;) {
        jp_skip_ws(p);
        char *key = NULL;
        size_t klen = 0;
        if (!jp_parse_string_raw(p, &key, &klen)) {
            json_free(v);
            return NULL;
        }
        /* Reject duplicate keys. */
        for (size_t i = 0; i < v->u.obj.len; i++) {
            if (v->u.obj.fields[i].key_len == klen &&
                memcmp(v->u.obj.fields[i].key, key, klen) == 0) {
                free(key);
                json_free(v);
                return NULL;
            }
        }
        jp_skip_ws(p);
        if (p->pos >= p->len || p->src[p->pos] != ':') {
            free(key);
            json_free(v);
            return NULL;
        }
        p->pos++;
        jp_skip_ws(p);
        JsonVal *fval = jp_parse_value(p);
        if (!fval) {
            free(key);
            json_free(v);
            return NULL;
        }
        if (v->u.obj.len == v->u.obj.cap) {
            size_t ncap = (v->u.obj.cap == 0) ? 8 : v->u.obj.cap * 2;
            JsonField *nf = (JsonField *)realloc(v->u.obj.fields, ncap * sizeof(JsonField));
            if (!nf) {
                free(key);
                json_free(fval);
                json_free(v);
                return NULL;
            }
            v->u.obj.fields = nf;
            v->u.obj.cap = ncap;
        }
        v->u.obj.fields[v->u.obj.len].key = key;
        v->u.obj.fields[v->u.obj.len].key_len = klen;
        v->u.obj.fields[v->u.obj.len].val = fval;
        v->u.obj.len++;

        jp_skip_ws(p);
        if (p->pos >= p->len) {
            json_free(v);
            return NULL;
        }
        if (p->src[p->pos] == '}') {
            p->pos++;
            p->depth--;
            return v;
        }
        if (p->src[p->pos] != ',') {
            json_free(v);
            return NULL;
        }
        p->pos++;
    }
}

static JsonVal *jp_parse_int(JsonParser *p) {
    bool neg = false;
    if (p->src[p->pos] == '-') {
        neg = true;
        p->pos++;
    }
    if (p->pos >= p->len || !isdigit((unsigned char)p->src[p->pos])) {
        return NULL;
    }
    uint64_t val = 0;
    if (p->src[p->pos] == '0') {
        p->pos++;
        if (p->pos < p->len && isdigit((unsigned char)p->src[p->pos])) {
            return NULL;
        }
    } else {
        while (p->pos < p->len && isdigit((unsigned char)p->src[p->pos])) {
            uint64_t d = (uint64_t)(p->src[p->pos++] - '0');
            if (val > ((uint64_t)INT64_MAX - d) / 10u) {
                return NULL;
            }
            val = val * 10u + d;
        }
    }
    /* Reject non-integer JSON floats/exponents in exact certificate schema. */
    if (p->pos < p->len && (p->src[p->pos] == '.' || p->src[p->pos] == 'e' || p->src[p->pos] == 'E')) {
        return NULL;
    }
    JsonVal *v = (JsonVal *)calloc(1, sizeof(JsonVal));
    if (!v) {
        return NULL;
    }
    v->type = J_INT;
    v->u.i = neg ? -(int64_t)val : (int64_t)val;
    return v;
}

static JsonVal *jp_parse_value(JsonParser *p) {
    jp_skip_ws(p);
    if (p->pos >= p->len) {
        return NULL;
    }
    char c = p->src[p->pos];
    if (c == '{') {
        return jp_parse_object(p);
    }
    if (c == '[') {
        return jp_parse_array(p);
    }
    if (c == '"') {
        char *s = NULL;
        size_t slen = 0;
        if (!jp_parse_string_raw(p, &s, &slen)) {
            return NULL;
        }
        JsonVal *v = (JsonVal *)calloc(1, sizeof(JsonVal));
        if (!v) {
            free(s);
            return NULL;
        }
        v->type = J_STR;
        v->u.s.ptr = s;
        v->u.s.len = slen;
        return v;
    }
    if (c == '-' || isdigit((unsigned char)c)) {
        return jp_parse_int(p);
    }
    if (p->len - p->pos >= 4 && memcmp(p->src + p->pos, "true", 4) == 0) {
        p->pos += 4;
        JsonVal *v = (JsonVal *)calloc(1, sizeof(JsonVal));
        if (!v) {
            return NULL;
        }
        v->type = J_BOOL;
        v->u.b = true;
        return v;
    }
    if (p->len - p->pos >= 5 && memcmp(p->src + p->pos, "false", 5) == 0) {
        p->pos += 5;
        JsonVal *v = (JsonVal *)calloc(1, sizeof(JsonVal));
        if (!v) {
            return NULL;
        }
        v->type = J_BOOL;
        v->u.b = false;
        return v;
    }
    if (p->len - p->pos >= 4 && memcmp(p->src + p->pos, "null", 4) == 0) {
        p->pos += 4;
        JsonVal *v = (JsonVal *)calloc(1, sizeof(JsonVal));
        if (!v) {
            return NULL;
        }
        v->type = J_NULL;
        return v;
    }
    return NULL;
}

static JsonVal *json_parse_all(const char *src, size_t len) {
    JsonParser p = { src, len, 0, 0 };
    JsonVal *root = jp_parse_value(&p);
    if (!root) {
        return NULL;
    }
    jp_skip_ws(&p);
    if (p.pos != p.len) {
        json_free(root);
        return NULL;
    }
    return root;
}

static const JsonVal *j_get(const JsonVal *obj, const char *key) {
    if (!obj || obj->type != J_OBJ) {
        return NULL;
    }
    size_t klen = strlen(key);
    for (size_t i = 0; i < obj->u.obj.len; i++) {
        if (obj->u.obj.fields[i].key_len == klen &&
            memcmp(obj->u.obj.fields[i].key, key, klen) == 0) {
            return obj->u.obj.fields[i].val;
        }
    }
    return NULL;
}

static void sha256_json_string(Sha256Ctx *ctx, const char *s, size_t len) {
    sha256_update_str(ctx, "\"");
    for (size_t i = 0; i < len; i++) {
        unsigned char c = (unsigned char)s[i];
        switch (c) {
            case '"': sha256_update_str(ctx, "\\\""); break;
            case '\\': sha256_update_str(ctx, "\\\\"); break;
            case '\b': sha256_update_str(ctx, "\\b"); break;
            case '\f': sha256_update_str(ctx, "\\f"); break;
            case '\n': sha256_update_str(ctx, "\\n"); break;
            case '\r': sha256_update_str(ctx, "\\r"); break;
            case '\t': sha256_update_str(ctx, "\\t"); break;
            default: {
                uint8_t b = (uint8_t)c;
                sha256_update(ctx, &b, 1);
                break;
            }
        }
    }
    sha256_update_str(ctx, "\"");
}

static int cmp_json_field_ptr(const void *a, const void *b) {
    const JsonField *fa = *(const JsonField *const *)a;
    const JsonField *fb = *(const JsonField *const *)b;
    size_t m = (fa->key_len < fb->key_len) ? fa->key_len : fb->key_len;
    int r = memcmp(fa->key, fb->key, m);
    if (r != 0) {
        return r;
    }
    if (fa->key_len < fb->key_len) {
        return -1;
    }
    if (fa->key_len > fb->key_len) {
        return 1;
    }
    return 0;
}

static bool sha256_json_canonical(Sha256Ctx *ctx, const JsonVal *v) {
    if (!v) {
        return false;
    }
    switch (v->type) {
        case J_NULL:
            sha256_update_str(ctx, "null");
            return true;
        case J_BOOL:
            sha256_update_str(ctx, v->u.b ? "true" : "false");
            return true;
        case J_INT: {
            char buf[32];
            int n = snprintf(buf, sizeof(buf), "%" PRId64, v->u.i);
            if (n < 0 || (size_t)n >= sizeof(buf)) {
                return false;
            }
            sha256_update(ctx, (const uint8_t *)buf, (size_t)n);
            return true;
        }
        case J_STR:
            sha256_json_string(ctx, v->u.s.ptr, v->u.s.len);
            return true;
        case J_ARR:
            sha256_update_str(ctx, "[");
            for (size_t i = 0; i < v->u.arr.len; i++) {
                if (i > 0) {
                    sha256_update_str(ctx, ",");
                }
                if (!sha256_json_canonical(ctx, v->u.arr.items[i])) {
                    return false;
                }
            }
            sha256_update_str(ctx, "]");
            return true;
        case J_OBJ: {
            sha256_update_str(ctx, "{");
            size_t n = v->u.obj.len;
            const JsonField **sorted = NULL;
            if (n > 0) {
                sorted = (const JsonField **)malloc(n * sizeof(const JsonField *));
                if (!sorted) {
                    return false;
                }
                for (size_t i = 0; i < n; i++) {
                    sorted[i] = &v->u.obj.fields[i];
                }
                qsort(sorted, n, sizeof(const JsonField *), cmp_json_field_ptr);
            }
            for (size_t i = 0; i < n; i++) {
                if (i > 0) {
                    sha256_update_str(ctx, ",");
                }
                sha256_json_string(ctx, sorted[i]->key, sorted[i]->key_len);
                sha256_update_str(ctx, ":");
                if (!sha256_json_canonical(ctx, sorted[i]->val)) {
                    free(sorted);
                    return false;
                }
            }
            free(sorted);
            sha256_update_str(ctx, "}");
            return true;
        }
    }
    return false;
}

/* =========================================================================
 * Exact small-matrix (dim 2 and 3) linear algebra & stability invariants
 * ========================================================================= */

typedef struct {
    int dim;
    Rat m[3][3];
} Mat;

typedef struct {
    int dim;
    Rat v[3];
} Vec;

static bool j_parse_rat(const JsonVal *v, Rat *out) {
    if (!v || v->type != J_STR) {
        return false;
    }
    return parse_strict_rat(v->u.s.ptr, v->u.s.len, out);
}

static bool j_parse_vec(const JsonVal *v, int dim, Vec *out) {
    if (!v || v->type != J_ARR || (int)v->u.arr.len != dim) {
        return false;
    }
    out->dim = dim;
    for (int i = 0; i < dim; i++) {
        if (!j_parse_rat(v->u.arr.items[i], &out->v[i])) {
            return false;
        }
    }
    return true;
}

static bool j_parse_mat(const JsonVal *v, int dim, Mat *out) {
    if (!v || v->type != J_ARR || (int)v->u.arr.len != dim) {
        return false;
    }
    out->dim = dim;
    for (int r = 0; r < dim; r++) {
        const JsonVal *row = v->u.arr.items[r];
        if (!row || row->type != J_ARR || (int)row->u.arr.len != dim) {
            return false;
        }
        for (int c = 0; c < dim; c++) {
            if (!j_parse_rat(row->u.arr.items[c], &out->m[r][c])) {
                return false;
            }
        }
    }
    return true;
}

static bool j_parse_rat_list(const JsonVal *v, int expected_len, Rat *out) {
    if (!v || v->type != J_ARR || (int)v->u.arr.len != expected_len) {
        return false;
    }
    for (int i = 0; i < expected_len; i++) {
        if (!j_parse_rat(v->u.arr.items[i], &out[i])) {
            return false;
        }
    }
    return true;
}

static Mat mat_eye(int dim) {
    Mat r;
    r.dim = dim;
    for (int i = 0; i < dim; i++) {
        for (int j = 0; j < dim; j++) {
            r.m[i][j] = rat_from_i64(i == j ? 1 : 0);
        }
    }
    return r;
}

static Mat mat_diag2(Rat d0, Rat d1) {
    Mat r = mat_eye(2);
    r.m[0][0] = d0;
    r.m[1][1] = d1;
    return r;
}

static Mat mat_diag3(Rat d0, Rat d1, Rat d2) {
    Mat r = mat_eye(3);
    r.m[0][0] = d0;
    r.m[1][1] = d1;
    r.m[2][2] = d2;
    return r;
}

static bool mat_eq(const Mat *a, const Mat *b) {
    if (a->dim != b->dim) {
        return false;
    }
    for (int i = 0; i < a->dim; i++) {
        for (int j = 0; j < a->dim; j++) {
            if (!rat_eq(a->m[i][j], b->m[i][j])) {
                return false;
            }
        }
    }
    return true;
}

static bool vec_eq(const Vec *a, const Vec *b) {
    if (a->dim != b->dim) {
        return false;
    }
    for (int i = 0; i < a->dim; i++) {
        if (!rat_eq(a->v[i], b->v[i])) {
            return false;
        }
    }
    return true;
}

static bool mat_is_symmetric(const Mat *m) {
    for (int i = 0; i < m->dim; i++) {
        for (int j = i + 1; j < m->dim; j++) {
            if (!rat_eq(m->m[i][j], m->m[j][i])) {
                return false;
            }
        }
    }
    return true;
}

static Mat mat_transpose(const Mat *m) {
    Mat r;
    r.dim = m->dim;
    for (int i = 0; i < m->dim; i++) {
        for (int j = 0; j < m->dim; j++) {
            r.m[i][j] = m->m[j][i];
        }
    }
    return r;
}

static bool mat_mul(const Mat *a, const Mat *b, Mat *out) {
    if (a->dim != b->dim) {
        return false;
    }
    int n = a->dim;
    out->dim = n;
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) {
            Rat acc = rat_from_i64(0);
            for (int k = 0; k < n; k++) {
                Rat prod;
                if (!rat_mul(a->m[i][k], b->m[k][j], &prod) ||
                    !rat_add(acc, prod, &acc)) {
                    return false;
                }
            }
            out->m[i][j] = acc;
        }
    }
    return true;
}

static bool mat_sub(const Mat *a, const Mat *b, Mat *out) {
    if (a->dim != b->dim) {
        return false;
    }
    out->dim = a->dim;
    for (int i = 0; i < a->dim; i++) {
        for (int j = 0; j < a->dim; j++) {
            if (!rat_sub(a->m[i][j], b->m[i][j], &out->m[i][j])) {
                return false;
            }
        }
    }
    return true;
}

static bool mat_vec(const Mat *a, const Vec *x, Vec *out) {
    if (a->dim != x->dim) {
        return false;
    }
    int n = a->dim;
    out->dim = n;
    for (int i = 0; i < n; i++) {
        Rat acc = rat_from_i64(0);
        for (int j = 0; j < n; j++) {
            Rat prod;
            if (!rat_mul(a->m[i][j], x->v[j], &prod) ||
                !rat_add(acc, prod, &acc)) {
                return false;
            }
        }
        out->v[i] = acc;
    }
    return true;
}

static bool lyapunov_residual(const Mat *a, const Mat *p, Mat *out) {
    Mat at = mat_transpose(a);
    Mat atp, atpa;
    if (!mat_mul(&at, p, &atp) || !mat_mul(&atp, a, &atpa) || !mat_sub(p, &atpa, out)) {
        return false;
    }
    return true;
}

static bool quad_form(const Mat *p, const Vec *v, Rat *out) {
    Vec pv;
    if (!mat_vec(p, v, &pv)) {
        return false;
    }
    Rat acc = rat_from_i64(0);
    for (int i = 0; i < v->dim; i++) {
        Rat prod;
        if (!rat_mul(v->v[i], pv.v[i], &prod) || !rat_add(acc, prod, &acc)) {
            return false;
        }
    }
    *out = acc;
    return true;
}

static bool euclid_norm_sq(const Vec *v, Rat *out) {
    Rat acc = rat_from_i64(0);
    for (int i = 0; i < v->dim; i++) {
        Rat sq;
        if (!rat_mul(v->v[i], v->v[i], &sq) || !rat_add(acc, sq, &acc)) {
            return false;
        }
    }
    *out = acc;
    return true;
}

static bool schur_cohn_2x2(const Mat *a, Rat *tr, Rat *det, Rat *m1, Rat *m2, Rat *m3) {
    Rat one = rat_from_i64(1);
    Rat p1, p2, s1;
    if (!rat_add(a->m[0][0], a->m[1][1], tr)) {
        return false;
    }
    if (!rat_mul(a->m[0][0], a->m[1][1], &p1) ||
        !rat_mul(a->m[0][1], a->m[1][0], &p2) ||
        !rat_sub(p1, p2, det)) {
        return false;
    }
    if (!rat_sub(one, *det, m1)) {
        return false;
    }
    if (!rat_add(one, *tr, &s1) || !rat_add(s1, *det, m2)) {
        return false;
    }
    if (!rat_sub(one, *tr, &s1) || !rat_add(s1, *det, m3)) {
        return false;
    }
    return true;
}

static bool sylvester_minors_2x2(const Mat *q, Rat *d1, Rat *d2) {
    Rat p1, p2;
    *d1 = q->m[0][0];
    if (!rat_mul(q->m[0][0], q->m[1][1], &p1) ||
        !rat_mul(q->m[0][1], q->m[1][0], &p2) ||
        !rat_sub(p1, p2, d2)) {
        return false;
    }
    return true;
}

static bool sylvester_minors_3x3(const Mat *q, Rat *d1, Rat *d2, Rat *d3) {
    if (!sylvester_minors_2x2(q, d1, d2)) {
        return false;
    }
    Rat a = q->m[0][0], b = q->m[0][1], c = q->m[0][2];
    Rat d = q->m[1][0], e = q->m[1][1], f = q->m[1][2];
    Rat g = q->m[2][0], h = q->m[2][1], k = q->m[2][2];
    Rat t1, t2, m0, m1, m2, c0, c1, c2, sum;
    if (!rat_mul(e, k, &t1) || !rat_mul(f, h, &t2) || !rat_sub(t1, t2, &m0)) {
        return false;
    }
    if (!rat_mul(d, k, &t1) || !rat_mul(f, g, &t2) || !rat_sub(t1, t2, &m1)) {
        return false;
    }
    if (!rat_mul(d, h, &t1) || !rat_mul(e, g, &t2) || !rat_sub(t1, t2, &m2)) {
        return false;
    }
    if (!rat_mul(a, m0, &c0) || !rat_mul(b, m1, &c1) || !rat_mul(c, m2, &c2)) {
        return false;
    }
    if (!rat_sub(c0, c1, &sum) || !rat_add(sum, c2, d3)) {
        return false;
    }
    return true;
}

static bool is_spd_2x2(const Mat *q, bool *ok_arith) {
    *ok_arith = true;
    if (!mat_is_symmetric(q)) {
        return false;
    }
    Rat d1, d2;
    if (!sylvester_minors_2x2(q, &d1, &d2)) {
        *ok_arith = false;
        return false;
    }
    return rat_is_pos(d1) && rat_is_pos(d2);
}

static bool is_spd_3x3(const Mat *q, bool *ok_arith) {
    *ok_arith = true;
    if (!mat_is_symmetric(q)) {
        return false;
    }
    Rat d1, d2, d3;
    if (!sylvester_minors_3x3(q, &d1, &d2, &d3)) {
        *ok_arith = false;
        return false;
    }
    return rat_is_pos(d1) && rat_is_pos(d2) && rat_is_pos(d3);
}

static bool make_curl(Rat a, Rat b, Mat *out) {
    Rat neg_b;
    if (!i128_neg(b.num, &neg_b.num)) {
        return false;
    }
    neg_b.den = b.den;
    out->dim = 2;
    out->m[0][0] = a;
    out->m[0][1] = neg_b;
    out->m[1][0] = b;
    out->m[1][1] = a;
    return true;
}

static bool make_shear_half(Rat s, Mat *out) {
    Rat half;
    if (!rat_make(1, 2, &half)) {
        return false;
    }
    out->dim = 2;
    out->m[0][0] = half;
    out->m[0][1] = s;
    out->m[1][0] = rat_from_i64(0);
    out->m[1][1] = half;
    return true;
}

static bool make_coupled_3x3(Rat q, Rat a, Rat b, Rat c1, Rat c2, Rat r, Mat *out) {
    Rat aq, bq, nbq, c1q, c2q, rq, zero = rat_from_i64(0);
    if (!rat_div(a, q, &aq) || !rat_div(b, q, &bq) ||
        !rat_div(c1, q, &c1q) || !rat_div(c2, q, &c2q) || !rat_div(r, q, &rq)) {
        return false;
    }
    nbq = bq;
    if (!i128_neg(bq.num, &nbq.num)) {
        return false;
    }
    out->dim = 3;
    out->m[0][0] = aq;   out->m[0][1] = nbq;  out->m[0][2] = c1q;
    out->m[1][0] = bq;   out->m[1][1] = aq;   out->m[1][2] = c2q;
    out->m[2][0] = zero; out->m[2][1] = zero; out->m[2][2] = rq;
    return true;
}

/* =========================================================================
 * Trajectory, binary64 control, and adversarial mutant verification
 * ========================================================================= */

static bool is_valid_sha256_hex(const char *s, size_t len) {
    if (!s || len != 64) {
        return false;
    }
    for (size_t i = 0; i < 64; i++) {
        char c = s[i];
        if (!((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f'))) {
            return false;
        }
    }
    return true;
}

static bool verify_trajectory(
    const Mat *a,
    const Mat *p,
    const JsonVal *traj,
    bool require_p_decay,
    bool require_euclid_spike,
    Rat *max_e_out,
    Rat *last_e_out,
    Rat *last_pe_out
) {
    if (!traj || traj->type != J_OBJ) {
        return false;
    }
    const JsonVal *j_steps = j_get(traj, "steps");
    const JsonVal *j_vecs = j_get(traj, "vectors");
    const JsonVal *j_euclid = j_get(traj, "euclid_sq");
    const JsonVal *j_pe = j_get(traj, "p_energy");
    if (!j_steps || j_steps->type != J_INT || j_steps->u.i < 1 || j_steps->u.i > 1000) {
        return false;
    }
    size_t steps = (size_t)j_steps->u.i;
    if (!j_vecs || j_vecs->type != J_ARR || j_vecs->u.arr.len != steps + 1 ||
        !j_euclid || j_euclid->type != J_ARR || j_euclid->u.arr.len != steps + 1 ||
        !j_pe || j_pe->type != J_ARR || j_pe->u.arr.len != steps + 1) {
        return false;
    }

    Vec cur;
    if (!j_parse_vec(j_vecs->u.arr.items[0], a->dim, &cur)) {
        return false;
    }
    Rat e0, pe0, claimed_e0, claimed_pe0;
    if (!euclid_norm_sq(&cur, &e0) || !quad_form(p, &cur, &pe0) ||
        !j_parse_rat(j_euclid->u.arr.items[0], &claimed_e0) ||
        !j_parse_rat(j_pe->u.arr.items[0], &claimed_pe0)) {
        return false;
    }
    if (!rat_eq(e0, claimed_e0) || !rat_eq(pe0, claimed_pe0)) {
        return false;
    }

    Rat max_e = e0;
    Rat prev_pe = pe0;
    Rat last_e = e0;
    Rat last_pe = pe0;

    for (size_t k = 1; k <= steps; k++) {
        Vec next_v, claimed_v;
        if (!mat_vec(a, &cur, &next_v) ||
            !j_parse_vec(j_vecs->u.arr.items[k], a->dim, &claimed_v) ||
            !vec_eq(&next_v, &claimed_v)) {
            return false;
        }
        cur = next_v;
        Rat ek, pek, claimed_ek, claimed_pek;
        if (!euclid_norm_sq(&cur, &ek) || !quad_form(p, &cur, &pek) ||
            !j_parse_rat(j_euclid->u.arr.items[k], &claimed_ek) ||
            !j_parse_rat(j_pe->u.arr.items[k], &claimed_pek)) {
            return false;
        }
        if (!rat_eq(ek, claimed_ek) || !rat_eq(pek, claimed_pek)) {
            return false;
        }
        if (rat_cmp(ek, max_e) > 0) {
            max_e = ek;
        }
        if (require_p_decay && !(rat_cmp(pek, prev_pe) < 0)) {
            return false;
        }
        prev_pe = pek;
        last_e = ek;
        last_pe = pek;
    }

    if (require_euclid_spike && !(rat_cmp(max_e, e0) > 0)) {
        return false;
    }
    *max_e_out = max_e;
    *last_e_out = last_e;
    *last_pe_out = last_pe;
    return true;
}

/* Volatile IEEE-754 binary64 negative control (cannot be folded at -O3). */
static bool binary64_collapses_at_2_54(void) {
    uint64_t den_u = (UINT64_C(1) << 54);
    uint64_t num_u = den_u - 1u;
    volatile double num_d = (double)num_u;
    volatile double den_d = (double)den_u;
    volatile double d_f64 = num_d / den_d;
    volatile double m1_f64 = 1.0 - d_f64;
    return (m1_f64 == 0.0);
}

/* Return true iff the forged mutant is REJECTED by independent verification. */
static bool verify_single_mutant(const JsonVal *mutant, const char true_sha[65]) {
    if (!mutant || mutant->type != J_OBJ) {
        return true;
    }
    const JsonVal *j_kind = j_get(mutant, "kind");
    const JsonVal *j_spec = j_get(mutant, "spec");
    if (!j_kind || j_kind->type != J_STR || !j_spec || j_spec->type != J_OBJ) {
        return true;
    }
    const char *kind = j_kind->u.s.ptr;

    if (strcmp(kind, "schur2_claim_stable") == 0) {
        Mat a;
        Rat claimed_tr, claimed_det, tr, det, m1, m2, m3;
        if (!j_parse_mat(j_get(j_spec, "A"), 2, &a) ||
            !j_parse_rat(j_get(j_spec, "claimed_trace"), &claimed_tr) ||
            !j_parse_rat(j_get(j_spec, "claimed_det"), &claimed_det) ||
            !schur_cohn_2x2(&a, &tr, &det, &m1, &m2, &m3)) {
            return true;
        }
        if (!rat_eq(claimed_tr, tr) || !rat_eq(claimed_det, det)) {
            return true;
        }
        if (rat_is_pos(m1) && rat_is_pos(m2) && rat_is_pos(m3)) {
            return false; /* FALSE ACCEPT */
        }
        return true;
    }

    if (strcmp(kind, "lyap2_claim_spd") == 0) {
        Mat a, p, q;
        bool ok_p = true, ok_q = true;
        if (!j_parse_mat(j_get(j_spec, "A"), 2, &a) ||
            !j_parse_mat(j_get(j_spec, "P"), 2, &p)) {
            return true;
        }
        if (!is_spd_2x2(&p, &ok_p) || !ok_p) {
            return true;
        }
        if (!lyapunov_residual(&a, &p, &q)) {
            return true;
        }
        if (is_spd_2x2(&q, &ok_q) && ok_q) {
            return false;
        }
        return true;
    }

    if (strcmp(kind, "direct_spd2") == 0) {
        Mat q;
        bool ok_q = true;
        if (!j_parse_mat(j_get(j_spec, "Q"), 2, &q)) {
            return true;
        }
        return !(is_spd_2x2(&q, &ok_q) && ok_q);
    }

    if (strcmp(kind, "lyap3_claim_spd") == 0) {
        Mat a, p, q;
        bool ok_p = true, ok_q = true;
        if (!j_parse_mat(j_get(j_spec, "A"), 3, &a) ||
            !j_parse_mat(j_get(j_spec, "P"), 3, &p)) {
            return true;
        }
        if (!is_spd_3x3(&p, &ok_p) || !ok_p) {
            return true;
        }
        if (!lyapunov_residual(&a, &p, &q)) {
            return true;
        }
        if (is_spd_3x3(&q, &ok_q) && ok_q) {
            return false;
        }
        return true;
    }

    if (strcmp(kind, "direct_spd3") == 0) {
        Mat q;
        bool ok_q = true;
        if (!j_parse_mat(j_get(j_spec, "Q"), 3, &q)) {
            return true;
        }
        return !(is_spd_3x3(&q, &ok_q) && ok_q);
    }

    if (strcmp(kind, "lyap_eq_check") == 0) {
        const JsonVal *j_dim = j_get(j_spec, "dim");
        if (!j_dim || j_dim->type != J_INT || (j_dim->u.i != 2 && j_dim->u.i != 3)) {
            return true;
        }
        int dim = (int)j_dim->u.i;
        Mat a, p, q_claimed, q_exact;
        bool ok_p = true, ok_q = true;
        if (!j_parse_mat(j_get(j_spec, "A"), dim, &a) ||
            !j_parse_mat(j_get(j_spec, "P"), dim, &p) ||
            !j_parse_mat(j_get(j_spec, "Q"), dim, &q_claimed)) {
            return true;
        }
        if (dim == 2 && (!is_spd_2x2(&p, &ok_p) || !ok_p)) {
            return true;
        }
        if (dim == 3 && (!is_spd_3x3(&p, &ok_p) || !ok_p)) {
            return true;
        }
        if (!lyapunov_residual(&a, &p, &q_exact)) {
            return true;
        }
        if (!mat_eq(&q_claimed, &q_exact) || !mat_is_symmetric(&q_claimed)) {
            return true;
        }
        if (dim == 2 && (!is_spd_2x2(&q_claimed, &ok_q) || !ok_q)) {
            return true;
        }
        if (dim == 3 && (!is_spd_3x3(&q_claimed, &ok_q) || !ok_q)) {
            return true;
        }
        return false;
    }

    if (strcmp(kind, "traj_check") == 0) {
        const JsonVal *j_dim = j_get(j_spec, "dim");
        const JsonVal *j_rpd = j_get(j_spec, "require_p_decay");
        const JsonVal *j_res = j_get(j_spec, "require_euclid_spike");
        const JsonVal *j_traj = j_get(j_spec, "trajectory");
        if (!j_dim || j_dim->type != J_INT || (j_dim->u.i != 2 && j_dim->u.i != 3) ||
            !j_rpd || j_rpd->type != J_BOOL || !j_res || j_res->type != J_BOOL) {
            return true;
        }
        int dim = (int)j_dim->u.i;
        Mat a, p;
        Rat max_e, last_e, last_pe;
        if (!j_parse_mat(j_get(j_spec, "A"), dim, &a) ||
            !j_parse_mat(j_get(j_spec, "P"), dim, &p)) {
            return true;
        }
        if (!verify_trajectory(&a, &p, j_traj, j_rpd->u.b, j_res->u.b, &max_e, &last_e, &last_pe)) {
            return true;
        }
        return false;
    }

    if (strcmp(kind, "rat_encoding") == 0) {
        Rat r;
        return !j_parse_rat(j_get(j_spec, "raw"), &r);
    }

    if (strcmp(kind, "sha256_check") == 0) {
        const JsonVal *j_cs = j_get(j_spec, "claimed_sha256");
        if (!j_cs || j_cs->type != J_STR || !is_valid_sha256_hex(j_cs->u.s.ptr, j_cs->u.s.len)) {
            return true;
        }
        return (memcmp(j_cs->u.s.ptr, true_sha, 64) != 0);
    }

    if (strcmp(kind, "binary64_control_claim") == 0) {
        const JsonVal *j_fc = j_get(j_spec, "claimed_f64_collapsed");
        const JsonVal *j_ep = j_get(j_spec, "claimed_exact_margin_pos");
        if (!j_fc || j_fc->type != J_BOOL || !j_ep || j_ep->type != J_BOOL) {
            return true;
        }
        i128 den54 = ((i128)1) << 54;
        Rat exact_m1, d54;
        if (!rat_make(den54 - 1, den54, &d54) || !rat_sub(rat_from_i64(1), d54, &exact_m1)) {
            return true;
        }
        bool true_collapsed = binary64_collapses_at_2_54();
        bool true_exact_pos = rat_is_pos(exact_m1);
        if (j_fc->u.b != true_collapsed || j_ep->u.b != true_exact_pos) {
            return true;
        }
        return false;
    }

    return true;
}

/* =========================================================================
 * Full certificate verification
 * ========================================================================= */

static const char *const TAMPER_CLASSES[6] = {
    "schur_margin_violation",
    "sylvester2_minor_violation",
    "sylvester3_minor_violation",
    "lyapunov_matrix_mismatch",
    "trajectory_energy_tamper",
    "encoding_hash_and_boundary_tamper"
};

static int find_tamper_class(const char *s) {
    for (int i = 0; i < 6; i++) {
        if (strcmp(s, TAMPER_CLASSES[i]) == 0) {
            return i;
        }
    }
    return -1;
}

static bool append_str(char *buf, size_t cap, size_t *pos, const char *s) {
    size_t n = strlen(s);
    if (*pos + n >= cap) {
        return false;
    }
    memcpy(buf + *pos, s, n);
    *pos += n;
    buf[*pos] = '\0';
    return true;
}

static bool append_rat(char *buf, size_t cap, size_t *pos, Rat r) {
    char tmp[100];
    if (!rat_fmt(r, tmp, sizeof(tmp))) {
        return false;
    }
    return append_str(buf, cap, pos, tmp);
}

static bool verify_certificate_bytes(
    const char *bytes,
    size_t len,
    char *report_out,
    size_t report_cap,
    char err_out[MAX_ERR_LEN]
) {
    err_out[0] = '\0';
    JsonVal *doc = json_parse_all(bytes, len);
    if (!doc || doc->type != J_OBJ) {
        snprintf(err_out, MAX_ERR_LEN, "invalid JSON root");
        json_free(doc);
        return false;
    }

    bool ok = false;
    size_t rpos = 0;
    report_out[0] = '\0';

    const JsonVal *payload = j_get(doc, "payload");
    const JsonVal *j_sha = j_get(doc, "payload_sha256");
    const JsonVal *mutants = j_get(doc, "mutants");
    if (!payload || payload->type != J_OBJ ||
        !j_sha || j_sha->type != J_STR || !is_valid_sha256_hex(j_sha->u.s.ptr, j_sha->u.s.len) ||
        !mutants || mutants->type != J_ARR) {
        snprintf(err_out, MAX_ERR_LEN, "missing payload/payload_sha256/mutants");
        goto done;
    }

    Sha256Ctx sha;
    sha256_init(&sha);
    if (!sha256_json_canonical(&sha, payload)) {
        snprintf(err_out, MAX_ERR_LEN, "failed to hash canonical payload");
        goto done;
    }
    char computed_sha[65];
    sha256_final_hex(&sha, computed_sha);
    if (memcmp(computed_sha, j_sha->u.s.ptr, 64) != 0) {
        snprintf(err_out, MAX_ERR_LEN, "payload SHA-256 mismatch");
        goto done;
    }

    const JsonVal *j_ver = j_get(payload, "schema_version");
    if (!j_ver || j_ver->type != J_INT || j_ver->u.i != 1) {
        snprintf(err_out, MAX_ERR_LEN, "unsupported schema_version");
        goto done;
    }

    if (!append_str(report_out, report_cap, &rpos, "CURL_SCHUR_CERT_V1\nPAYLOAD_SHA256=") ||
        !append_str(report_out, report_cap, &rpos, computed_sha) ||
        !append_str(report_out, report_cap, &rpos, "\n")) {
        snprintf(err_out, MAX_ERR_LEN, "report buffer overflow");
        goto done;
    }

    /* Module 1: 4 complex-curl collapse cases */
    const JsonVal *curl_cases = j_get(payload, "module1_curl_cases");
    if (!curl_cases || curl_cases->type != J_ARR || curl_cases->u.arr.len != 4) {
        snprintf(err_out, MAX_ERR_LEN, "expected 4 module1 curl cases");
        goto done;
    }
    for (size_t idx = 0; idx < 4; idx++) {
        const JsonVal *c = curl_cases->u.arr.items[idx];
        if (!c || c->type != J_OBJ) {
            snprintf(err_out, MAX_ERR_LEN, "invalid module1 case object");
            goto done;
        }
        const JsonVal *j_name = j_get(c, "name");
        const JsonVal *j_reg = j_get(c, "expected_regime");
        if (!j_name || j_name->type != J_STR || !j_reg || j_reg->type != J_STR) {
            snprintf(err_out, MAX_ERR_LEN, "module1 missing name/regime");
            goto done;
        }
        Rat a_val, b_val, tr_c, det_c, m_c[3], sm_c[2];
        Mat a_mat, p_mat, q_claimed, a_expected, eye2 = mat_eye(2);
        if (!j_parse_rat(j_get(c, "a"), &a_val) ||
            !j_parse_rat(j_get(c, "b"), &b_val) ||
            !j_parse_mat(j_get(c, "A"), 2, &a_mat) ||
            !j_parse_mat(j_get(c, "P"), 2, &p_mat) ||
            !j_parse_mat(j_get(c, "Q"), 2, &q_claimed) ||
            !j_parse_rat(j_get(c, "trace"), &tr_c) ||
            !j_parse_rat(j_get(c, "det"), &det_c) ||
            !j_parse_rat_list(j_get(c, "margins"), 3, m_c) ||
            !j_parse_rat_list(j_get(c, "sylvester_minors"), 2, sm_c)) {
            snprintf(err_out, MAX_ERR_LEN, "module1 parse error");
            goto done;
        }
        if (!make_curl(a_val, b_val, &a_expected) || !mat_eq(&a_mat, &a_expected) ||
            !mat_eq(&p_mat, &eye2)) {
            snprintf(err_out, MAX_ERR_LEN, "module1 matrix/metric mismatch");
            goto done;
        }
        Mat at = mat_transpose(&a_mat), gram_l, gram_r;
        Rat a2, b2, r2;
        if (!mat_mul(&at, &a_mat, &gram_l) || !mat_mul(&a_mat, &at, &gram_r) ||
            !rat_mul(a_val, a_val, &a2) || !rat_mul(b_val, b_val, &b2) ||
            !rat_add(a2, b2, &r2)) {
            snprintf(err_out, MAX_ERR_LEN, "module1 Gram overflow");
            goto done;
        }
        Mat exp_gram = mat_diag2(r2, r2);
        if (!mat_eq(&gram_l, &exp_gram) || !mat_eq(&gram_r, &exp_gram)) {
            snprintf(err_out, MAX_ERR_LEN, "module1 curl Gram identity failed");
            goto done;
        }
        Rat tr, det, m1, m2, m3;
        if (!schur_cohn_2x2(&a_mat, &tr, &det, &m1, &m2, &m3) ||
            !rat_eq(tr, tr_c) || !rat_eq(det, det_c) ||
            !rat_eq(m1, m_c[0]) || !rat_eq(m2, m_c[1]) || !rat_eq(m3, m_c[2])) {
            snprintf(err_out, MAX_ERR_LEN, "module1 Schur-Cohn mismatch");
            goto done;
        }
        Mat q_exact;
        Rat d1, d2;
        if (!lyapunov_residual(&a_mat, &p_mat, &q_exact) || !mat_eq(&q_exact, &q_claimed) ||
            !sylvester_minors_2x2(&q_exact, &d1, &d2) ||
            !rat_eq(d1, sm_c[0]) || !rat_eq(d2, sm_c[1])) {
            snprintf(err_out, MAX_ERR_LEN, "module1 Lyapunov/Sylvester mismatch");
            goto done;
        }
        bool is_schur = rat_is_pos(m1) && rat_is_pos(m2) && rat_is_pos(m3);
        bool is_disk = (rat_cmp(r2, rat_from_i64(1)) < 0);
        if (is_schur != is_disk) {
            snprintf(err_out, MAX_ERR_LEN, "module1 collapse equivalence failed");
            goto done;
        }
        const char *reg = j_reg->u.s.ptr;
        bool is_stable_reg = (strcmp(reg, "stable") == 0);
        Rat max_e, last_e, last_pe;
        if (!verify_trajectory(&a_mat, &p_mat, j_get(c, "trajectory"), is_stable_reg, false,
                               &max_e, &last_e, &last_pe)) {
            snprintf(err_out, MAX_ERR_LEN, "module1 trajectory failed");
            goto done;
        }
        bool ok_spd = true;
        if (is_stable_reg) {
            if (!(is_schur && is_spd_2x2(&q_exact, &ok_spd) && ok_spd &&
                  rat_cmp(last_e, rat_from_i64(1)) < 0)) {
                snprintf(err_out, MAX_ERR_LEN, "module1 stable check failed");
                goto done;
            }
        } else if (strcmp(reg, "boundary") == 0) {
            if (!(!is_schur && rat_is_zero(m1) && rat_is_zero(d1) && rat_is_zero(d2) &&
                  rat_eq(last_e, rat_from_i64(1)))) {
                snprintf(err_out, MAX_ERR_LEN, "module1 boundary check failed");
                goto done;
            }
        } else if (strcmp(reg, "unstable") == 0) {
            if (!(!is_schur && rat_is_neg(m1) && rat_is_neg(d1) &&
                  rat_cmp(last_e, rat_from_i64(1)) > 0)) {
                snprintf(err_out, MAX_ERR_LEN, "module1 unstable check failed");
                goto done;
            }
        } else {
            snprintf(err_out, MAX_ERR_LEN, "module1 unknown regime");
            goto done;
        }

        if (!append_str(report_out, report_cap, &rpos, "M1 ") ||
            !append_str(report_out, report_cap, &rpos, j_name->u.s.ptr) ||
            !append_str(report_out, report_cap, &rpos, " regime=") ||
            !append_str(report_out, report_cap, &rpos, reg) ||
            !append_str(report_out, report_cap, &rpos, " r2=") || !append_rat(report_out, report_cap, &rpos, r2) ||
            !append_str(report_out, report_cap, &rpos, " m1=") || !append_rat(report_out, report_cap, &rpos, m1) ||
            !append_str(report_out, report_cap, &rpos, " m2=") || !append_rat(report_out, report_cap, &rpos, m2) ||
            !append_str(report_out, report_cap, &rpos, " m3=") || !append_rat(report_out, report_cap, &rpos, m3) ||
            !append_str(report_out, report_cap, &rpos, " d1=") || !append_rat(report_out, report_cap, &rpos, d1) ||
            !append_str(report_out, report_cap, &rpos, " d2=") || !append_rat(report_out, report_cap, &rpos, d2) ||
            !append_str(report_out, report_cap, &rpos, " max_e=") || !append_rat(report_out, report_cap, &rpos, max_e) ||
            !append_str(report_out, report_cap, &rpos, " last_e=") || !append_rat(report_out, report_cap, &rpos, last_e) ||
            !append_str(report_out, report_cap, &rpos, "\n")) {
            snprintf(err_out, MAX_ERR_LEN, "report buffer overflow");
            goto done;
        }
    }

    /* Module 2: 2x2 non-normal shear */
    const JsonVal *m2_sec = j_get(payload, "module2_shear");
    if (!m2_sec || m2_sec->type != J_OBJ) {
        snprintf(err_out, MAX_ERR_LEN, "missing module2_shear");
        goto done;
    }
    Rat s_val, tr_sc, det_sc, m_sc[3], m_crit_c;
    Mat a_shear, a_shear_exp;
    if (!j_parse_rat(j_get(m2_sec, "s"), &s_val) ||
        !j_parse_mat(j_get(m2_sec, "A"), 2, &a_shear) ||
        !make_shear_half(s_val, &a_shear_exp) || !mat_eq(&a_shear, &a_shear_exp) ||
        !j_parse_rat(j_get(m2_sec, "trace"), &tr_sc) ||
        !j_parse_rat(j_get(m2_sec, "det"), &det_sc) ||
        !j_parse_rat_list(j_get(m2_sec, "margins"), 3, m_sc) ||
        !j_parse_rat(j_get(m2_sec, "M_crit"), &m_crit_c)) {
        snprintf(err_out, MAX_ERR_LEN, "module2 parse/matrix mismatch");
        goto done;
    }
    Rat tr_s, det_s, m1_s, m2_s, m3_s;
    if (!schur_cohn_2x2(&a_shear, &tr_s, &det_s, &m1_s, &m2_s, &m3_s) ||
        !(rat_is_pos(m1_s) && rat_is_pos(m2_s) && rat_is_pos(m3_s)) ||
        !rat_eq(tr_s, tr_sc) || !rat_eq(det_s, det_sc) ||
        !rat_eq(m1_s, m_sc[0]) || !rat_eq(m2_s, m_sc[1]) || !rat_eq(m3_s, m_sc[2])) {
        snprintf(err_out, MAX_ERR_LEN, "module2 Schur-Cohn mismatch");
        goto done;
    }
    Rat s2, t16s2, m_crit_exact;
    if (!rat_mul(s_val, s_val, &s2) ||
        !rat_mul(rat_from_i64(16), s2, &t16s2) ||
        !rat_div(t16s2, rat_from_i64(9), &m_crit_exact) ||
        !rat_eq(m_crit_c, m_crit_exact)) {
        snprintf(err_out, MAX_ERR_LEN, "module2 M_crit mismatch");
        goto done;
    }

    const JsonVal *id_m2 = j_get(m2_sec, "identity_metric");
    const JsonVal *ps_m2 = j_get(m2_sec, "pass_metric");
    const JsonVal *bn_m2 = j_get(m2_sec, "boundary_metric");
    const JsonVal *fl_m2 = j_get(m2_sec, "fail_metric");
    if (!id_m2 || !ps_m2 || !bn_m2 || !fl_m2) {
        snprintf(err_out, MAX_ERR_LEN, "module2 missing metric blocks");
        goto done;
    }

    Mat p_eye, q_eye_c, q_eye, eye2 = mat_eye(2);
    Rat d1_i, d2_i, sm_i[2];
    if (!j_parse_mat(j_get(id_m2, "P"), 2, &p_eye) || !mat_eq(&p_eye, &eye2) ||
        !j_parse_mat(j_get(id_m2, "Q"), 2, &q_eye_c) ||
        !lyapunov_residual(&a_shear, &p_eye, &q_eye) || !mat_eq(&q_eye, &q_eye_c) ||
        !sylvester_minors_2x2(&q_eye, &d1_i, &d2_i) ||
        !j_parse_rat_list(j_get(id_m2, "sylvester_minors"), 2, sm_i) ||
        !rat_eq(d1_i, sm_i[0]) || !rat_eq(d2_i, sm_i[1]) ||
        !(rat_is_pos(d1_i) && rat_is_neg(d2_i))) {
        snprintf(err_out, MAX_ERR_LEN, "module2 identity metric failed");
        goto done;
    }

    Rat m_pass, d1_p, d2_p, sm_p[2];
    Mat p_pass, q_pass_c, q_pass;
    bool ok_p2 = true;
    if (!j_parse_rat(j_get(ps_m2, "M"), &m_pass) ||
        !j_parse_mat(j_get(ps_m2, "P"), 2, &p_pass)) {
        snprintf(err_out, MAX_ERR_LEN, "module2 pass metric parse failed");
        goto done;
    }
    Mat exp_pp = mat_diag2(rat_from_i64(1), m_pass);
    if (!mat_eq(&p_pass, &exp_pp) || !is_spd_2x2(&p_pass, &ok_p2) || !ok_p2 ||
        !j_parse_mat(j_get(ps_m2, "Q"), 2, &q_pass_c) ||
        !lyapunov_residual(&a_shear, &p_pass, &q_pass) || !mat_eq(&q_pass, &q_pass_c) ||
        !sylvester_minors_2x2(&q_pass, &d1_p, &d2_p) ||
        !j_parse_rat_list(j_get(ps_m2, "sylvester_minors"), 2, sm_p) ||
        !rat_eq(d1_p, sm_p[0]) || !rat_eq(d2_p, sm_p[1]) ||
        !(rat_is_pos(d1_p) && rat_is_pos(d2_p))) {
        snprintf(err_out, MAX_ERR_LEN, "module2 pass metric failed");
        goto done;
    }

    Rat m_bnd, d1_b, d2_b, sm_b[2];
    Mat p_bnd, q_bnd_c, q_bnd;
    if (!j_parse_rat(j_get(bn_m2, "M"), &m_bnd) || !rat_eq(m_bnd, m_crit_exact) ||
        !j_parse_mat(j_get(bn_m2, "P"), 2, &p_bnd)) {
        snprintf(err_out, MAX_ERR_LEN, "module2 boundary metric parse failed");
        goto done;
    }
    Mat exp_pb = mat_diag2(rat_from_i64(1), m_bnd);
    if (!mat_eq(&p_bnd, &exp_pb) ||
        !j_parse_mat(j_get(bn_m2, "Q"), 2, &q_bnd_c) ||
        !lyapunov_residual(&a_shear, &p_bnd, &q_bnd) || !mat_eq(&q_bnd, &q_bnd_c) ||
        !sylvester_minors_2x2(&q_bnd, &d1_b, &d2_b) ||
        !j_parse_rat_list(j_get(bn_m2, "sylvester_minors"), 2, sm_b) ||
        !rat_eq(d1_b, sm_b[0]) || !rat_eq(d2_b, sm_b[1]) ||
        !(rat_is_pos(d1_b) && rat_is_zero(d2_b))) {
        snprintf(err_out, MAX_ERR_LEN, "module2 boundary metric failed");
        goto done;
    }

    Rat m_fail, d1_f, d2_f, sm_f[2], w_val, w_val_c;
    Mat p_fail, q_fail_c, q_fail;
    Vec w_vec;
    if (!j_parse_rat(j_get(fl_m2, "M"), &m_fail) ||
        !j_parse_mat(j_get(fl_m2, "P"), 2, &p_fail)) {
        snprintf(err_out, MAX_ERR_LEN, "module2 fail metric parse failed");
        goto done;
    }
    Mat exp_pf = mat_diag2(rat_from_i64(1), m_fail);
    if (!mat_eq(&p_fail, &exp_pf) ||
        !j_parse_mat(j_get(fl_m2, "Q"), 2, &q_fail_c) ||
        !lyapunov_residual(&a_shear, &p_fail, &q_fail) || !mat_eq(&q_fail, &q_fail_c) ||
        !sylvester_minors_2x2(&q_fail, &d1_f, &d2_f) ||
        !j_parse_rat_list(j_get(fl_m2, "sylvester_minors"), 2, sm_f) ||
        !rat_eq(d1_f, sm_f[0]) || !rat_eq(d2_f, sm_f[1]) ||
        !j_parse_vec(j_get(fl_m2, "negative_witness_vec"), 2, &w_vec) ||
        !j_parse_rat(j_get(fl_m2, "negative_witness_val"), &w_val_c) ||
        !quad_form(&q_fail, &w_vec, &w_val) || !rat_eq(w_val, w_val_c) ||
        !(rat_is_pos(d1_f) && rat_is_neg(d2_f) && rat_is_neg(w_val))) {
        snprintf(err_out, MAX_ERR_LEN, "module2 fail metric failed");
        goto done;
    }

    Rat s_max_e, s_last_e, s_last_pe;
    if (!verify_trajectory(&a_shear, &p_pass, j_get(m2_sec, "trajectory"), true, true,
                           &s_max_e, &s_last_e, &s_last_pe) ||
        !(rat_cmp(s_max_e, rat_from_i64(256)) > 0 && rat_cmp(s_last_e, rat_from_i64(1)) < 0)) {
        snprintf(err_out, MAX_ERR_LEN, "module2 trajectory spike/collapse failed");
        goto done;
    }

    if (!append_str(report_out, report_cap, &rpos, "M2 shear s=") || !append_rat(report_out, report_cap, &rpos, s_val) ||
        !append_str(report_out, report_cap, &rpos, " m_crit=") || !append_rat(report_out, report_cap, &rpos, m_crit_exact) ||
        !append_str(report_out, report_cap, &rpos, " eye_d1=") || !append_rat(report_out, report_cap, &rpos, d1_i) ||
        !append_str(report_out, report_cap, &rpos, " eye_d2=") || !append_rat(report_out, report_cap, &rpos, d2_i) ||
        !append_str(report_out, report_cap, &rpos, " pass_d1=") || !append_rat(report_out, report_cap, &rpos, d1_p) ||
        !append_str(report_out, report_cap, &rpos, " pass_d2=") || !append_rat(report_out, report_cap, &rpos, d2_p) ||
        !append_str(report_out, report_cap, &rpos, " bnd_d2=") || !append_rat(report_out, report_cap, &rpos, d2_b) ||
        !append_str(report_out, report_cap, &rpos, " fail_d2=") || !append_rat(report_out, report_cap, &rpos, d2_f) ||
        !append_str(report_out, report_cap, &rpos, " fail_w=") || !append_rat(report_out, report_cap, &rpos, w_val) ||
        !append_str(report_out, report_cap, &rpos, " peak_e=") || !append_rat(report_out, report_cap, &rpos, s_max_e) ||
        !append_str(report_out, report_cap, &rpos, " last_e=") || !append_rat(report_out, report_cap, &rpos, s_last_e) ||
        !append_str(report_out, report_cap, &rpos, " last_pe=") || !append_rat(report_out, report_cap, &rpos, s_last_pe) ||
        !append_str(report_out, report_cap, &rpos, "\n")) {
        snprintf(err_out, MAX_ERR_LEN, "report buffer overflow");
        goto done;
    }

    /* Module 3a: 3x3 coupled curl-shear Sylvester inertia */
    const JsonVal *m3_sec = j_get(payload, "module3_coupled_3x3");
    if (!m3_sec || m3_sec->type != J_OBJ) {
        snprintf(err_out, MAX_ERR_LEN, "missing module3_coupled_3x3");
        goto done;
    }
    const JsonVal *pr = j_get(m3_sec, "params");
    Rat q_v, a_v, b_v, c1_v, c2_v, r_v, m3_crit_c;
    Mat a3, a3_exp;
    if (!pr || pr->type != J_OBJ ||
        !j_parse_rat(j_get(pr, "q"), &q_v) ||
        !j_parse_rat(j_get(pr, "a"), &a_v) ||
        !j_parse_rat(j_get(pr, "b"), &b_v) ||
        !j_parse_rat(j_get(pr, "c1"), &c1_v) ||
        !j_parse_rat(j_get(pr, "c2"), &c2_v) ||
        !j_parse_rat(j_get(pr, "r"), &r_v) ||
        !j_parse_mat(j_get(m3_sec, "A"), 3, &a3) ||
        !make_coupled_3x3(q_v, a_v, b_v, c1_v, c2_v, r_v, &a3_exp) || !mat_eq(&a3, &a3_exp) ||
        !j_parse_rat(j_get(m3_sec, "M_crit"), &m3_crit_c)) {
        snprintf(err_out, MAX_ERR_LEN, "module3 parse/matrix mismatch");
        goto done;
    }
    Rat q2, a2v, b2v, c12, c22, r2v, csum, absum, num3, fac1, fac2, den3, m3_crit;
    if (!rat_mul(q_v, q_v, &q2) || !rat_mul(a_v, a_v, &a2v) || !rat_mul(b_v, b_v, &b2v) ||
        !rat_mul(c1_v, c1_v, &c12) || !rat_mul(c2_v, c2_v, &c22) || !rat_mul(r_v, r_v, &r2v) ||
        !rat_add(c12, c22, &csum) || !rat_mul(q2, csum, &num3) ||
        !rat_add(a2v, b2v, &absum) || !rat_sub(q2, absum, &fac1) ||
        !rat_sub(q2, r2v, &fac2) || !rat_mul(fac1, fac2, &den3) ||
        !rat_div(num3, den3, &m3_crit) || !rat_eq(m3_crit, m3_crit_c)) {
        snprintf(err_out, MAX_ERR_LEN, "module3 M_crit mismatch");
        goto done;
    }

    const JsonVal *id_m3 = j_get(m3_sec, "identity_metric");
    const JsonVal *fl_m3 = j_get(m3_sec, "fail_metric");
    const JsonVal *ps_m3 = j_get(m3_sec, "pass_metric");
    if (!id_m3 || !fl_m3 || !ps_m3) {
        snprintf(err_out, MAX_ERR_LEN, "module3 missing metric blocks");
        goto done;
    }

    Rat m3_i, i1, i2, i3, sm3_i[3];
    Mat p3_i, q3_i_c, q3_i, eye3 = mat_eye(3);
    if (!j_parse_rat(j_get(id_m3, "M"), &m3_i) || !rat_eq(m3_i, rat_from_i64(1)) ||
        !j_parse_mat(j_get(id_m3, "P"), 3, &p3_i) || !mat_eq(&p3_i, &eye3) ||
        !j_parse_mat(j_get(id_m3, "Q"), 3, &q3_i_c) ||
        !lyapunov_residual(&a3, &p3_i, &q3_i) || !mat_eq(&q3_i, &q3_i_c) ||
        !sylvester_minors_3x3(&q3_i, &i1, &i2, &i3) ||
        !j_parse_rat_list(j_get(id_m3, "sylvester_minors"), 3, sm3_i) ||
        !rat_eq(i1, sm3_i[0]) || !rat_eq(i2, sm3_i[1]) || !rat_eq(i3, sm3_i[2]) ||
        !(rat_is_pos(i1) && rat_is_pos(i2) && rat_is_neg(i3))) {
        snprintf(err_out, MAX_ERR_LEN, "module3 identity metric failed");
        goto done;
    }

    Rat m3_f, f1, f2, f3, sm3_f[3];
    Mat p3_f, q3_f_c, q3_f;
    if (!j_parse_rat(j_get(fl_m3, "M"), &m3_f) ||
        !j_parse_mat(j_get(fl_m3, "P"), 3, &p3_f)) {
        snprintf(err_out, MAX_ERR_LEN, "module3 fail metric parse failed");
        goto done;
    }
    Mat exp_p3f = mat_diag3(rat_from_i64(1), rat_from_i64(1), m3_f);
    if (!mat_eq(&p3_f, &exp_p3f) ||
        !j_parse_mat(j_get(fl_m3, "Q"), 3, &q3_f_c) ||
        !lyapunov_residual(&a3, &p3_f, &q3_f) || !mat_eq(&q3_f, &q3_f_c) ||
        !sylvester_minors_3x3(&q3_f, &f1, &f2, &f3) ||
        !j_parse_rat_list(j_get(fl_m3, "sylvester_minors"), 3, sm3_f) ||
        !rat_eq(f1, sm3_f[0]) || !rat_eq(f2, sm3_f[1]) || !rat_eq(f3, sm3_f[2]) ||
        !(rat_is_pos(f1) && rat_is_pos(f2) && rat_is_neg(f3))) {
        snprintf(err_out, MAX_ERR_LEN, "module3 fail metric failed");
        goto done;
    }

    Rat m3_p, p1, p2, p3, sm3_p[3];
    Mat p3_p, q3_p_c, q3_p;
    bool ok_p3 = true;
    if (!j_parse_rat(j_get(ps_m3, "M"), &m3_p) ||
        !j_parse_mat(j_get(ps_m3, "P"), 3, &p3_p)) {
        snprintf(err_out, MAX_ERR_LEN, "module3 pass metric parse failed");
        goto done;
    }
    Mat exp_p3p = mat_diag3(rat_from_i64(1), rat_from_i64(1), m3_p);
    if (!mat_eq(&p3_p, &exp_p3p) || !is_spd_3x3(&p3_p, &ok_p3) || !ok_p3 ||
        !j_parse_mat(j_get(ps_m3, "Q"), 3, &q3_p_c) ||
        !lyapunov_residual(&a3, &p3_p, &q3_p) || !mat_eq(&q3_p, &q3_p_c) ||
        !sylvester_minors_3x3(&q3_p, &p1, &p2, &p3) ||
        !j_parse_rat_list(j_get(ps_m3, "sylvester_minors"), 3, sm3_p) ||
        !rat_eq(p1, sm3_p[0]) || !rat_eq(p2, sm3_p[1]) || !rat_eq(p3, sm3_p[2]) ||
        !(rat_is_pos(p1) && rat_is_pos(p2) && rat_is_pos(p3))) {
        snprintf(err_out, MAX_ERR_LEN, "module3 pass metric failed");
        goto done;
    }

    Rat c_max_e, c_last_e, c_last_pe;
    if (!verify_trajectory(&a3, &p3_p, j_get(m3_sec, "trajectory"), true, true,
                           &c_max_e, &c_last_e, &c_last_pe) ||
        !(rat_cmp(c_max_e, rat_from_i64(6)) > 0 && rat_cmp(c_last_e, rat_from_i64(1)) < 0)) {
        snprintf(err_out, MAX_ERR_LEN, "module3 trajectory spike/collapse failed");
        goto done;
    }

    if (!append_str(report_out, report_cap, &rpos, "M3 coupled3 m_crit=") || !append_rat(report_out, report_cap, &rpos, m3_crit) ||
        !append_str(report_out, report_cap, &rpos, " eye_d3=") || !append_rat(report_out, report_cap, &rpos, i3) ||
        !append_str(report_out, report_cap, &rpos, " fail_d3=") || !append_rat(report_out, report_cap, &rpos, f3) ||
        !append_str(report_out, report_cap, &rpos, " pass_d1=") || !append_rat(report_out, report_cap, &rpos, p1) ||
        !append_str(report_out, report_cap, &rpos, " pass_d2=") || !append_rat(report_out, report_cap, &rpos, p2) ||
        !append_str(report_out, report_cap, &rpos, " pass_d3=") || !append_rat(report_out, report_cap, &rpos, p3) ||
        !append_str(report_out, report_cap, &rpos, " peak_e=") || !append_rat(report_out, report_cap, &rpos, c_max_e) ||
        !append_str(report_out, report_cap, &rpos, " last_e=") || !append_rat(report_out, report_cap, &rpos, c_last_e) ||
        !append_str(report_out, report_cap, &rpos, " last_pe=") || !append_rat(report_out, report_cap, &rpos, c_last_pe) ||
        !append_str(report_out, report_cap, &rpos, "\n")) {
        snprintf(err_out, MAX_ERR_LEN, "report buffer overflow");
        goto done;
    }

    /* Module 3b: volatile IEEE-754 binary64 negative control */
    const JsonVal *b64 = j_get(payload, "module3_binary64_control");
    if (!b64 || b64->type != J_OBJ) {
        snprintf(err_out, MAX_ERR_LEN, "missing module3_binary64_control");
        goto done;
    }
    const JsonVal *j_eb = j_get(b64, "exponent_bits");
    const JsonVal *j_num = j_get(b64, "num");
    const JsonVal *j_den = j_get(b64, "den");
    const JsonVal *j_fc = j_get(b64, "f64_collapsed_to_zero");
    int64_t den54_i = INT64_C(1) << 54;
    int64_t num54_i = den54_i - 1;
    if (!j_eb || j_eb->type != J_INT || j_eb->u.i != 54 ||
        !j_den || j_den->type != J_INT || j_den->u.i != den54_i ||
        !j_num || j_num->type != J_INT || j_num->u.i != num54_i ||
        !j_fc || j_fc->type != J_BOOL || !j_fc->u.b) {
        snprintf(err_out, MAX_ERR_LEN, "binary64 control parameter mismatch");
        goto done;
    }
    Mat a_b64;
    Rat tr_b, det_b, m1_b, m2_b, m3_b, tr_bc, det_bc, m_bc[3], exp_det, exp_m1;
    if (!j_parse_mat(j_get(b64, "A"), 2, &a_b64) ||
        !schur_cohn_2x2(&a_b64, &tr_b, &det_b, &m1_b, &m2_b, &m3_b) ||
        !rat_make((i128)num54_i, (i128)den54_i, &exp_det) ||
        !rat_make(1, (i128)den54_i, &exp_m1) ||
        !rat_is_zero(tr_b) || !rat_eq(det_b, exp_det) || !rat_eq(m1_b, exp_m1) ||
        !j_parse_rat(j_get(b64, "trace"), &tr_bc) || !rat_eq(tr_b, tr_bc) ||
        !j_parse_rat(j_get(b64, "det"), &det_bc) || !rat_eq(det_b, det_bc) ||
        !j_parse_rat_list(j_get(b64, "margins"), 3, m_bc) ||
        !rat_eq(m1_b, m_bc[0]) || !rat_eq(m2_b, m_bc[1]) || !rat_eq(m3_b, m_bc[2]) ||
        !(rat_is_pos(m1_b) && rat_is_pos(m2_b) && rat_is_pos(m3_b)) ||
        !binary64_collapses_at_2_54()) {
        snprintf(err_out, MAX_ERR_LEN, "binary64 control check failed");
        goto done;
    }

    if (!append_str(report_out, report_cap, &rpos, "M3 binary64_control exact_m1=") ||
        !append_rat(report_out, report_cap, &rpos, m1_b) ||
        !append_str(report_out, report_cap, &rpos, " exact_stable=1 f64_m1_is_zero=1\n")) {
        snprintf(err_out, MAX_ERR_LEN, "report buffer overflow");
        goto done;
    }

    /* Adversarial mutant replay */
    size_t class_killed[6] = { 0, 0, 0, 0, 0, 0 };
    size_t class_total[6] = { 0, 0, 0, 0, 0, 0 };
    size_t n_mut = mutants->u.arr.len;
    size_t total_killed = 0;

    for (size_t i = 0; i < n_mut; i++) {
        const JsonVal *m = mutants->u.arr.items[i];
        if (!m || m->type != J_OBJ) {
            snprintf(err_out, MAX_ERR_LEN, "invalid mutant object");
            goto done;
        }
        const JsonVal *j_id = j_get(m, "id");
        const JsonVal *j_tc = j_get(m, "tamper_class");
        if (!j_id || j_id->type != J_STR || j_id->u.s.len == 0 ||
            !j_tc || j_tc->type != J_STR) {
            snprintf(err_out, MAX_ERR_LEN, "mutant missing id/tamper_class");
            goto done;
        }
        /* Check uniqueness of mutant id. */
        for (size_t j = 0; j < i; j++) {
            const JsonVal *prev_id = j_get(mutants->u.arr.items[j], "id");
            if (prev_id && prev_id->type == J_STR &&
                prev_id->u.s.len == j_id->u.s.len &&
                memcmp(prev_id->u.s.ptr, j_id->u.s.ptr, j_id->u.s.len) == 0) {
                snprintf(err_out, MAX_ERR_LEN, "duplicate mutant id");
                goto done;
            }
        }
        int cidx = find_tamper_class(j_tc->u.s.ptr);
        if (cidx < 0) {
            snprintf(err_out, MAX_ERR_LEN, "unknown tamper_class");
            goto done;
        }
        class_total[cidx]++;
        if (!verify_single_mutant(m, computed_sha)) {
            snprintf(err_out, MAX_ERR_LEN, "mutant FALSE ACCEPT: %s", j_id->u.s.ptr);
            goto done;
        }
        class_killed[cidx]++;
        total_killed++;
    }

    for (int i = 0; i < 6; i++) {
        if (class_total[i] < 12 || class_killed[i] != class_total[i]) {
            snprintf(err_out, MAX_ERR_LEN, "tamper class incomplete: %s", TAMPER_CLASSES[i]);
            goto done;
        }
    }
    if (total_killed < 72 || total_killed != n_mut) {
        snprintf(err_out, MAX_ERR_LEN, "insufficient mutant kill count");
        goto done;
    }

    char linebuf[256];
    int n = snprintf(linebuf, sizeof(linebuf), "MUTANTS_KILLED=%zu/%zu FALSE_ACCEPTS=0\n",
                     total_killed, n_mut);
    if (n < 0 || !append_str(report_out, report_cap, &rpos, linebuf)) {
        snprintf(err_out, MAX_ERR_LEN, "report buffer overflow");
        goto done;
    }
    for (int i = 0; i < 6; i++) {
        n = snprintf(linebuf, sizeof(linebuf), "CLASS %s killed=%zu/%zu\n",
                     TAMPER_CLASSES[i], class_killed[i], class_total[i]);
        if (n < 0 || !append_str(report_out, report_cap, &rpos, linebuf)) {
            snprintf(err_out, MAX_ERR_LEN, "report buffer overflow");
            goto done;
        }
    }
    if (!append_str(report_out, report_cap, &rpos, "VERDICT=PASS\n")) {
        snprintf(err_out, MAX_ERR_LEN, "report buffer overflow");
        goto done;
    }

    ok = true;
done:
    json_free(doc);
    return ok;
}

static char *read_entire_file(const char *path, size_t *len_out) {
    FILE *fp = fopen(path, "rb");
    if (!fp) {
        return NULL;
    }
    if (fseek(fp, 0, SEEK_END) != 0) {
        fclose(fp);
        return NULL;
    }
    long sz = ftell(fp);
    if (sz < 0 || sz > 16 * 1024 * 1024) {
        fclose(fp);
        return NULL;
    }
    if (fseek(fp, 0, SEEK_SET) != 0) {
        fclose(fp);
        return NULL;
    }
    char *buf = (char *)malloc((size_t)sz + 1u);
    if (!buf) {
        fclose(fp);
        return NULL;
    }
    size_t nread = fread(buf, 1, (size_t)sz, fp);
    fclose(fp);
    if (nread != (size_t)sz) {
        free(buf);
        return NULL;
    }
    buf[sz] = '\0';
    *len_out = (size_t)sz;
    return buf;
}

int main(int argc, char **argv) {
    const char *path = NULL;
    long bench_iters = 0;

    if (argc == 2) {
        path = argv[1];
    } else if (argc == 4 && strcmp(argv[1], "--bench") == 0) {
        char *endp = NULL;
        errno = 0;
        bench_iters = strtol(argv[2], &endp, 10);
        if (errno != 0 || !endp || *endp != '\0' || bench_iters < 1 || bench_iters > 1000000) {
            fprintf(stderr, "error: --bench requires an integer in [1, 1000000]\n");
            return 2;
        }
        path = argv[3];
    } else {
        fprintf(stderr, "usage: %s [--bench N] <certificate.json>\n", argv[0]);
        return 2;
    }

    size_t flen = 0;
    char *bytes = read_entire_file(path, &flen);
    if (!bytes) {
        fprintf(stderr, "error: failed to read %s\n", path);
        return 1;
    }

    char *report = (char *)malloc(MAX_REPORT_CAP);
    if (!report) {
        free(bytes);
        return 1;
    }
    char err[MAX_ERR_LEN];

    if (bench_iters > 0) {
        struct timespec t0, t1;
        if (clock_gettime(CLOCK_MONOTONIC, &t0) != 0) {
            free(report);
            free(bytes);
            return 1;
        }
        for (long i = 0; i < bench_iters; i++) {
            if (!verify_certificate_bytes(bytes, flen, report, MAX_REPORT_CAP, err)) {
                fprintf(stderr, "VERIFICATION_FAILED: %s\n", err);
                free(report);
                free(bytes);
                return 1;
            }
        }
        if (clock_gettime(CLOCK_MONOTONIC, &t1) != 0) {
            free(report);
            free(bytes);
            return 1;
        }
        double elapsed = (double)(t1.tv_sec - t0.tv_sec) +
                         (double)(t1.tv_nsec - t0.tv_nsec) * 1e-9;
        double rate = (elapsed > 0.0) ? ((double)bench_iters / elapsed) : 0.0;
        fputs(report, stdout);
        fprintf(stderr, "BENCH_ITERATIONS=%ld BENCH_ELAPSED_SEC=%.6f BENCH_CHECKS_PER_SEC=%.1f\n",
                bench_iters, elapsed, rate);
    } else {
        if (!verify_certificate_bytes(bytes, flen, report, MAX_REPORT_CAP, err)) {
            fprintf(stderr, "VERIFICATION_FAILED: %s\n", err);
            free(report);
            free(bytes);
            return 1;
        }
        fputs(report, stdout);
    }

    free(report);
    free(bytes);
    return 0;
}
