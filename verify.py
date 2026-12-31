#!/usr/bin/env python3
"""Exact finite examples for entangled split-state codes (Python 3.8+).

Theorems 1 and 2 are analytic. Their resource assumptions differ.
These checks do not implement the full encoder or prove asymptotic security.
"""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd


def check(ok, message="failed exact check"):
    if not ok:
        raise ArithmeticError(message)


def clog(n):
    check(n > 0)
    return (n - 1).bit_length()


def offset_units(x):
    # Tabulate an upper bound rounded outwards in units of 2^360.
    return (x + (1 << 360) - 1) >> 360


def uniform_lengths():
    # Logarithms of dyadic lengths, with n=2^L. No arrays of that size.
    # The offsets are exact. C0 is a test value for the expander constant.
    print("Last two columns bound log2(n/p), log2(n/b) in units of 2^360.")
    print("Mode  log2(L)  A  C0  u  log2(J/u)  p-offset  b-offset")
    for fixed in (False, True):
        for C0 in (4, 32, 1024):
            for logL in (1023, 2047, 4095):
                L = 1 << logL
                Z = clog(L + 1)
                A = 16 if fixed else L
                G = (A + Z) ** 2
                g = clog(G)
                # Use Q=floor(n/(2^1024 G^3)). R and m have exact log
                # lengths. q is floor(log Q), even for non-dyadic G.
                q = L - 1024 - clog(G**3)
                R = q - 3
                alpha = 1054 + 4 * g  # lower bound alpha >= 2^(-alpha)
                c0 = 12 + 3 * clog(C0)
                u = 1056 + clog(G**4) + 100 + c0
                c = Q(1, 1 << (240 + c0))
                a = c / (1 << 100)
                J = 4 * u * a.denominator
                t0 = 40 * u
                m = R - 10 * J - t0
                d = m - 14
                s = d - 40 - logL
                p = s - 12
                check(8 <= A <= L and R > t0 + 2 * J and 0 < s < m < R)
                check(J * a == 4 * u and J == u << (342 + c0))
                check(8 * a / c < Q(1, 1 << 95))
                check(120 + 16 - 10 * u <= -120 - (240 + c0) - 2 * (alpha + 2))
                check(m + 2 < R - J - 100 - alpha - 2 and m - 100 > clog((J + 1) * 10 * u + 3))
                check(R - alpha > m)
                # Bounds on log2 M and log2 D including the two field words.
                M = L - R
                D = M + J + 1 + J * clog(C0 + 1) + 2 * (402 + t0 + 2 * J) + R - m
                bmin = min(m - alpha - 12, L - alpha - 6 - D)
                check(2 * logL < min(bmin, p) and D < L)
                # Report terms are each at most Q/4. Use an upper
                # bound on alpha here, in the opposite direction.
                amin = 1054 + 4 * (g - 1)
                check(max(m + 1, L - amin - 6, M + R - amin + 3, R) <= q - 2)
                steps = 3 + q - s + int(G & (G - 1) != 0)
                check(s + steps == L - 1024 - (G**3).bit_length() + 1 + 3)
                check(q + 1 + clog(256 * steps + 16) + 3 < L - clog(A))
                check(max(m + 3, L - amin - 6) + 3 < L - clog(A))
                check(s + 13 + logL + 3 < d - 12)
                check(logL + 100 < p and logL + 11 < bmin and (J + 1) * 10 * u + 1 < L)
                check(8 <= 128 // 2 and Q(1, 4096) <= Q(1, 2048))
                check(Q(1, 128) + Q(2, 1 << 14) + Q(1, 1 << 33) < Q(1, 6))
                check(Q(1, 1 << 14) + Q(1, 1 << 18) < Q(1, 256))
                # A single exponent in G works throughout the table.
                check(L - min(bmin, p) <= logL + (1 << (362 + c0)) * (g - 1))
                if C0 == 4 and logL in (1023, 4095):
                    print(
                        "fixed" if fixed else "uniform",
                        logL,
                        str(A) if fixed else "L",
                        C0,
                        u,
                        342 + c0,
                        offset_units(L - p),
                        offset_units(L - bmin),
                    )
    # Check the margins on a second grid. Non-dyadic L, arbitrary A
    # and non-dyadic expansion constants require distinct roundings.
    cases = 0
    for e in (1024, 2150, 4200):
        for L in (2**e + 1, 3 * 2 ** (e - 1) - 3, 2 ** (e + 1) - 1):
            Z = clog(L + 1)
            for A in (8, 9, 101, 2 * Z, 1 << (e // 2), L - 1, L):
                G = (A + Z) ** 2
                q = L - 1024 - clog(G**3)
                R = q - 3
                alpha = 1054 + clog(G**4)
                for C0 in (2, 3, 5, 11, 31, 513, 1025, 1 << 40):
                    u = 1168 + clog(G**4) + clog(C0**3)
                    height = (u * C0**3) << 354
                    m = R - 10 * height - 40 * u
                    s = m - 54 - clog(L)
                    p = s - 12
                    max_rows = (
                        (L - R)
                        + height
                        + 1
                        + height * clog(C0 + 1)
                        + 2 * (402 + 40 * u + 2 * height)
                        + R
                        - m
                    )
                    b_min = min(m - alpha - 12, L - alpha - 6 - max_rows)
                    power = 500 + (1176 + clog(C0**3)) * (16 + clog(C0 + 1)) * (C0**3 << 354)
                    check(L - min(p, b_min) <= clog(L) + power * (G.bit_length() - 1))
                    check(min(p, b_min) > 2 * clog(L))
                    check(R - alpha > m and m + 2 < R - height - 102 - alpha)
                    steps = q + 3 - s + int(G & (G - 1) != 0)
                    check(q + 1 + clog(256 * steps + 16) + 3 < L - clog(A))
                    cases += 1
    check(cases == 504)
    # Elementary rounding checks for lengths and geometric stopping.
    for N in (64, 101, 256):
        for h in range(2, N // 2, 3):
            for m in range(2, 18):
                D = (N - h) // m + 1
                check((D - 1) * m <= N - h < D * m)
                b = (N // 8) // D
                check(8 * b * (N - h) < m * N)
    for a in (Q(1, 4), Q(1, 9), Q(1, 23)):
        for e in (1, 3, 9):
            P = 1
            while (1 - a) ** P > Q(1, 1 << e):
                P += 1
            check((1 - a) ** P <= Q(1, 1 << e) < (1 - a) ** (P - 1))


def bounded_lengths():
    # L is log2(n). Operate only on exponents of very large powers.
    for A, C0 in product((8, 16, 127, 257, 10001), (4, 33, 1024)):
        v = clog(A + C0)
        G = (A + C0) ** 2
        c0log = 12 + clog(C0**3)
        u = 1056 + clog(G**4) + 100 + c0log
        J = (u * C0**3) << 354
        check(u <= 1200 + 12 * v and J <= u << (356 + 3 * v))
        check(120 + 16 - 10 * u <= -120 - 240 - c0log - 2 * (1056 + 4 * clog(G)))
        check(A * (256 * (10 * J + 40 * u + 122) + 16) < (1 << 1020) * G**3)
        for L in (1 << 1023, 1 << 4095):
            report = L - 1024 - clog(G**3)
            R = report - 3
            m = R - 10 * J - 40 * u
            d = m - 14
            s = d - 100
            p = s - 12
            field = s + 40
            H = field + 6
            check(p > 0 and d < m < R < report)
            check(5 + 8 * 2**10 < 2 ** (40 + 12 + 10))  # marker and padding at p=1024
            check(max(3 + field, clog(252) + H) < d)
            # Short transcripts, in units of s. Here 32p+8p+2 <= s.
            check((6 + 63 * 64) * (1 << 40) + 33 < (1 << 52))
            check(s + 52 < d - 20 and d < report)
            check(2 ** (field - s) * Q(1, 1 << 28) == 4096)
            # Explicit coefficient in the Schmidt-number hypothesis.
            check(L - 1132 - 10 * J - 40 * u - clog(G**3) <= s + 11)
            # Conditional-entropy continuity after one-bit hashing.
            ev = Q(3, 1 << 38)
            check(2 * (Q(4, 1 << 512) + Q(1, 1 << 400)) <= Q(1, 1 << 76))
            check(16 * ev < (Q(1, 1 << 16) - ev) ** 2)
            check(4096 - 2048 - 1 > 31)
            check(128 > 4 * 31 + 1 and 14 * (1 << 40) > 4 * 31 + 1)
            check(6 - 64 < -1 and 18 - 64 // 2 == -14)
            # Upper and lower bounds on -log2(alpha).
            alpha = 1054 + clog(G**4)
            amin = alpha - 1
            M = L - R
            D = M + J + 1 + J * clog(C0 + 1) + 2 * (402 + 40 * u + 2 * J) + R - m
            bmin = min(m - alpha - 12, L - alpha - 6 - D)
            check(R >= 40 * u + 2 * J and R - alpha > m)
            check(m + 2 < R - J - 100 - alpha - 2)
            check(m - 100 > clog((J + 1) * 10 * u + 3))
            check(min(p, bmin) > 2 * clog(L) and D < L)
            check(max(m + 1, L - amin - 6, M + R - amin + 3, R) <= report - 2)
            steps = 3 + report - s + int(G & (G - 1) != 0)
            check(steps <= 10 * J + 40 * u + 122)
            check(report + 1 + clog(256 * steps + 16) + 3 < L - clog(A))
            check(max(m + 3, L - amin - 6) + 3 < L - clog(A))
            check(Q(1, 128) + Q(2, 1 << 14) + Q(1, 1 << 33) < Q(1, 6))
            check(Q(1, 1 << 14) + Q(1, 1 << 18) < Q(1, 256))


def count_ledger():
    delta = Q(1, 1 << 28)
    # Density bound q^(-loss) / 2^c. Use M>=2^40.
    loss, c = delta, 1
    for level in range(6):
        check((1 - loss) * (1 << 40) > c + 6)
        loss, c = 2 * loss, 2 * c + 2
        check(c == 3 * 2 ** (level + 1) - 2)
    check((256 * delta - loss) * (1 << 40) >= c)
    check(256 * delta == Q(1, 1 << 20))
    # At K>=64 use r=1/K and cancel common powers for monotone bounds.
    r = Q(1, 64)
    check(Q(1, 2) - r * r >= r * r)  # edges after low left degrees
    check(1 - r**5 >= r and 1 - 4 * r * r >= r)
    check(1 - r >= r and Q(1, 2) - r >= r)
    walk = 5 + 2 * 14
    cross = walk + 9
    right = 2 * cross + 5
    slope = walk + right + 12
    e = slope + cross + 9
    check((walk, cross, right, slope, e) == (33, 42, 89, 134, 185))
    check(5 * (walk + 5) + 2 * 5 == 200)
    ratio = 2 * (2 * e + 200) + 5
    check(ratio == 1145)
    check(3 * ratio + 400 == 3835 and 3 * ratio + 205 < 4000)
    check((4000 + 10) * 256 * delta < 1 and 24 * 256 * delta < 1)


def field_product(a, b, modulus=19):
    size = 1 << (modulus.bit_length() - 1)
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a >= size:
            a ^= modulus
    return out


def orbit(a, modulus):
    out = []
    while a not in out:
        out.append(a)
        a = field_product(a, a, modulus)
    check(out[0] == a)
    return out


def binary_rank(columns):
    pivots = {}
    for c in columns:
        while c:
            b = c.bit_length() - 1
            if b not in pivots:
                pivots[b] = c
                break
            c ^= pivots[b]
    return len(pivots)


def labels():
    for degree, modulus in ((8, 0x11B), (16, 0x1100B)):
        for a in range(1, 1 << degree):
            conj = orbit(a, modulus)
            if binary_rank(conj) == degree:
                break
        check(len(conj) == degree and binary_rank(conj) == degree)
        # Full normal orbit and the Frobenius period give a field here.
        t = 0
        for v in conj:
            t ^= v
        check(t == 1)
        used = {0, 1}
        for bits in product("01", repeat=(degree - 5) // 2):
            raw = ("1110" + "".join("0" + b for b in bits)).ljust(degree, "0")
            c = 0
            for b, v in zip(raw, conj):
                if b == "1":
                    c ^= v
            cycle = orbit(c, modulus)
            check(len(cycle) == degree and used.isdisjoint(cycle))
            used.update(cycle)


WEIGHTS = (32, 16, 8, 4, 2, 1)


def addresses(c, t):
    i, j, k = t
    return i, j, k, i ^ j, i ^ field_product(c, j), i ^ field_product(k, j)


def fibers():
    q = 16
    check(set(orbit(2, 19)).isdisjoint(orbit(6, 19)))
    for c in range(2, q):
        rows = [
            addresses(c, (i, j, k))
            for i, j, k in product(range(q), range(1, q), range(q))
            if k not in (0, 1, c)
        ]
        check(len(set(rows)) == q * (q - 1) * (q - 3))
        for l in range(6):
            check(max(Counter(x[l] for x in rows).values()) <= q * q)
            for h in range(l):
                freq = Counter((x[h], x[l]) for x in rows)
                check(max(freq.values()) <= q)
    for l, w in enumerate(WEIGHTS):
        check(sum(WEIGHTS[l + 1 :]) == w - 1)


def rank_of_evaluations(points):
    # Actual binary matrix of (a0,a1,a2,a3) -> evaluations over GF(16).
    cols = []
    for i, b in product(range(4), range(4)):
        v = 0
        for x in points:
            y = 1 << b
            for _ in range(i):
                y = field_product(y, x)
            v = (v << 4) | y
        cols.append(v)
    return binary_rank(cols)


def loss(rows):
    total = 0
    for w, points in zip(WEIGHTS, zip(*rows)):
        r = rank_of_evaluations(points)
        check(r == 4 * len(set(points)))
        total += w * (len(rows) - r // 4)
    return total


def fourth_order():
    a = [addresses(2, t) for t in ((4, 1, 3), (8, 2, 3), (12, 3, 3), (3, 4, 3))]
    b = [addresses(6, t) for t in ((12, 12, 4), (10, 11, 4), (13, 13, 5), (11, 10, 5))]
    for l in (1, 2, 3, 4):
        counts = Counter()
        for ix in combinations(range(4), l):
            first = loss([a[i] for i in ix])
            second = loss([b[i] for i in ix])
            counts[first, second] += 1
            # Honest rank exceeds changed rank precisely when its loss
            # from full rank is smaller. Reversing the labels changes the test.
            honest = 63 * l - first
            changed = 63 * l - second
            check((honest > changed) == (l == 4))
            if l == 4:
                check(honest - changed == 4 and not (changed > honest))
        if l == 2:
            check(counts == {(8, 8): 2, (8, 4): 2, (8, 2): 2})
        if l == 3:
            check(counts == {(16, 14): 4})
        if l == 4:
            check(counts == {(24, 28): 1})


def ratio_test():
    # Exhaustive graphs of injections on three points of GF(8).
    def m(a, b):
        return field_product(a, b, 11)

    F = range(8)
    inv = {i: next(j for j in F if m(i, j) == 1) for i in F if i}
    automorphisms = {tuple(F)}
    for _ in range(2):
        automorphisms |= {tuple(m(y, y) for y in f) for f in automorphisms}
    check(len(automorphisms) == 3)
    splits = Counter()
    for domain in combinations(F, 3):
        for image in permutations(F, 3):
            L = tuple(zip(domain, image))
            dif = {(a ^ b, u ^ v) for (a, u), (b, v) in product(L, repeat=2)}
            ratios = {
                (m(a, inv[b]), m(u, inv[v])) for (a, u), (b, v) in product(dif, repeat=2) if b
            }
            check({r for r, _ in ratios} == set(F))
            if len(ratios) > 8:
                splits["nonunique"] += 1
                continue
            phi = tuple(dict(ratios)[i] for i in F)
            add_ok = all(phi[i ^ j] == phi[i] ^ phi[j] for i, j in product(F, repeat=2))
            mul_ok = all(phi[m(i, j)] == m(phi[i], phi[j]) for i, j in product(F, repeat=2))
            check((add_ok and mul_ok) == (phi in automorphisms))
            splits["field" if add_ok and mul_ok else "closure"] += 1
    check(sum(splits.values()) == 56 * 336 and splits["field"] and len(splits) >= 2)
    # A singular coefficient gives full quadratic growth.
    S = [(x, m(x, x)) for x in F]
    for c, d in product(F, repeat=2):
        if bool(c) != bool(d):
            sums = {(x ^ m(c, y), u ^ m(d, v)) for (x, u), (y, v) in product(S, repeat=2)}
            check(len(sums) == len(S) ** 2)


def mm(A, B):
    return tuple(tuple(sum(a * b for a, b in zip(row, col)) for col in zip(*B)) for row in A)


def add(*args):
    return tuple(tuple(map(sum, zip(*rows))) for rows in zip(*args))


def scale(c, A):
    return tuple(tuple(c * x for x in row) for row in A)


def sub(A, B):
    return add(A, scale(-1, B))


def trans(A):
    return tuple(zip(*A))


def tr(A):
    return sum(A[i][i] for i in range(len(A)))


def identity(n):
    return tuple(tuple(Q(i == j) for i in range(n)) for j in range(n))


def det(A):
    return A[0][0] * A[1][1] - A[1][0] * A[0][1]


def inverse(A):
    (a, b), (c, d) = A
    return scale(Q(1, det(A)), ((d, -b), (-c, a)))


def psd(A):
    check(A == trans(A))
    while A:
        if A[0][0] < 0:
            return False
        if A[0][0] == 0:
            if any(A[0]):
                return False
            A = tuple(row[1:] for row in A[1:])
        else:
            A = tuple(
                tuple(A[i][j] - Q(A[i][0] * A[0][j], A[0][0]) for j in range(1, len(A)))
                for i in range(1, len(A))
            )
    return True


I = identity(2)
O = scale(0, I)


def solve(A, b):
    T = [list(map(Q, row)) + [Q(z)] for row, z in zip(A, b)]
    for j in range(len(T)):
        l = next(i for i in range(j, len(T)) if T[i][j])
        T[l], T[j] = T[j], T[l]
        T[j] = [x / T[j][j] for x in T[j]]
        for i in range(len(T)):
            if i != j:
                f = T[i][j]
                T[i] = [a - f * z for a, z in zip(T[i], T[j])]
    return tuple(row[-1] for row in T)


def petz():
    # Resolvent on amplitude X sqrt(D), with F X + t X D = F.
    def mat(v):
        return (v[:2], v[2:])

    def flat(A):
        return A[0] + A[1]

    def opt(D, F, t):
        def action(x):
            return add(mm(F, x), scale(t, mm(x, D)))

        A = trans(tuple(flat(action(mat(v))) for v in identity(4)))
        X = mat(solve(A, flat(F)))
        check(action(X) == F)
        return X

    def norm2(X, D):
        return tr(mm(mm(trans(X), X), D))

    states = ((((6, 1), (1, 2)), ((3, -1), (-1, 6))), (((4, 2), (2, 4)), ((2, 1), (1, 5))))
    check(mm(states[0][0], states[1][0]) != mm(states[1][0], states[0][0]))
    common = tuple(add(*row) for row in states)
    for t in (Q(1, 2), Q(1), Q(4), Q(16)):
        for w in range(2):
            D = add(*(row[w] for row in states))
            F = add(*common)
            X = opt(D, F, t)
            gap = tr(mm(D, X))
            err = extra = 0
            for row, Fi in zip(states, common):
                Di = row[w]
                Y = opt(Di, Fi, t)
                gap -= tr(mm(Di, Y))
                err += norm2(sub(X, Y), Di)
                extra += norm2(trans(sub(X, Y)), Fi) / t
            check(gap == err + extra and gap > err > 0)


def signed_overlap():
    def proj(a, b):
        return scale(Q(1, a * a + b * b), ((a * a, a * b), (a * b, b * b)))

    E, G, F = proj(3, 4), proj(3, -4), proj(1, 0)
    A = add(scale(2, I), G)
    B = sub(add(scale(3, I), F), G)
    check(psd(sub(A, E)) and psd(sub(B, E)) and tr(add(A, B)) == 11)
    check(tr(mm(E, mm(G, F))) == Q(-63, 625))
    # Classical comparison on a finite table of conditional laws.
    attainable = set()
    for split in product(range(4), repeat=4):
        total = sum(split)
        if not total:
            continue
        w = (split[0] + split[1], split[2] + split[3])
        for s in (0, 1):
            den = split[s] + split[2 + s]
            if den:
                mean = sum(
                    Q(split[2 * i + s], den) * Q(w[i] * den, total * split[2 * i + s])
                    for i in (0, 1)
                    if split[2 * i + s]
                )
                active = sum(w[i] for i in (0, 1) if split[2 * i + s])
                check(mean == Q(active, total) and 0 < mean <= 1)
                attainable.add(mean)
    check({Q(1), Q(1, 2), Q(1, 4)} <= attainable)


def groups(M, matching):
    old = []
    i = j = 0

    def packet(k, side):
        return [side * 2 * M + 2 * k + b for b in range(2)]

    for a, b in list(matching) + [(M, M)]:
        for k in range(i, a):
            old += packet(k, 0)
        for k in range(j, b):
            old += packet(k, 1)
        if a != M:
            old += [x for p in zip(packet(a, 0), packet(b, 1)) for x in p]
        i, j = a + 1, b + 1
    for start in (0, 2 * M):
        check([x for x in old if start <= x < start + 2 * M] == list(range(start, start + 2 * M)))
    for a, b in matching:
        for j in range(2):
            check(old.index(2 * a + j) // 4 == old.index(2 * M + 2 * b + j) // 4)
    return [old[i : i + 4] for i in range(0, len(old), 4)]


def grouping():
    for M in (1, 2, 3, 4, 5):
        for k in range(M + 1):
            for A, B in product(combinations(range(M), k), repeat=2):
                g = groups(M, tuple(zip(A, B)))
                check(len(g) == M and all(len(v) == 4 for v in g))
    # An exact Poincare check for all scalar vectors and hence all Hilbert
    # vectors on this finite list. It uses the complete graph on four packets.
    M = 4
    n = 4 * M
    L = [tuple((i, i) for i in range(M))]
    L += [((i, j),) for i, j in product(range(M), repeat=2) if i != j]
    D = [[Q(0) for _ in range(n)] for _ in range(n)]
    for matching in L:
        for g in groups(M, matching):
            for i, j in product(g, repeat=2):
                D[i][j] += Q(4 * (i == j) - 1, 4 * len(L))
    P = tuple(tuple(Q(n * (i == j) - 1, n) for i in range(n)) for j in range(n))
    check(psd(sub(D, scale(Q(1, 128), P))))
    # Adaptive grouping at a second height still preserves the order of
    # each of the four original sources.
    for l, h in product(L, ((), ((0, 1),), ((1, 0),), ((0, 0), (1, 1)))):
        v = groups(M, l)
        packed = v + [[x + n for x in w] for w in v]
        whole = [j for gg in groups(M // 2, h) for i in gg for j in packed[i]]
        check(sorted(whole) == list(range(2 * n)))
        for j in range(4):
            check(
                [x for x in whole if x // (2 * M) == j] == list(range(2 * M * j, 2 * M * (j + 1)))
            )


def rotations():
    # Integer circulant numerator, with zero row sum. Its first entry
    # controls the trace, so the choice below uses exactly the trace rule.
    for M in (2, 4, 8, 16, 32):
        k = 16 * clog(M)
        w = [M - 1] + [-1] * (M - 1)
        choices = []
        for _ in range(k):
            j = min(range(M), key=lambda z: w[z] + w[-z])
            choices.append(j)
            nxt = [4 * w[i] + w[(i + j) % M] + w[(i - j) % M] for i in range(M)]
            check(0 <= nxt[0] <= 4 * w[0] and sum(nxt) == 0)
            w = nxt
        check(Q(27, 16) ** (k // 4) > M)
        # Test the exact Laplacian gap without trigonometric evaluations.
        lap = [[Q(0) for _ in range(M)] for _ in range(M)]
        for j in choices:
            parts = [
                tuple((i, i + j) for i in range(M - j)),
                tuple((i, i + j - M) for i in range(M - j, M)),
            ]
            for part in parts:
                groups(M, part)
                for x, y in part:
                    lap[x][x] += 1
                    lap[y][y] += 1
                    lap[x][y] -= 1
                    lap[y][x] -= 1
        P = tuple(tuple(Q(M * (i == j) - 1, M) for j in range(M)) for i in range(M))
        check(psd(sub(lap, scale(k, P))))


def spectral_bins():
    # Two-bit labels with a qubit of side information. The two conditional
    # bin sums have incompatible eigenspaces. The source has min-entropy 1.
    X = ((0, 1), (1, 0))
    Z = ((1, 0), (0, -1))

    def proj(P, z):
        return scale(Q(1, 2), add(I, scale((-1) ** z, P)))

    A = {
        (a, b): scale(
            Q(1, 8), add(I, scale(Q(3 * (-1) ** a, 5), Z), scale(Q(4 * (-1) ** b, 5), X))
        )
        for a, b in product((0, 1), repeat=2)
    }
    check(add(*A.values()) == scale(Q(1, 2), I))
    check(all(psd(D) and psd(sub(scale(Q(1, 4), I), D)) for D in A.values()))

    def bins(states, f):
        return tuple(add(*(D for v, D in states.items() if f(*v) == z)) for z in (0, 1))

    def compressed(states, f, P):
        return {v: mm(mm(proj(P, f(*v)), D), proj(P, f(*v))) for v, D in states.items()}

    for f, P, lo, hi in (
        (lambda a, b: a, Z, Q(1, 10), Q(2, 5)),
        (lambda a, b: b, X, Q(1, 20), Q(9, 20)),
    ):
        for z, D in enumerate(bins(A, f)):
            check(D == add(scale(lo, proj(P, 1 - z)), scale(hi, proj(P, z))))
            check(lo < Q(1, 4) < hi)
        H = compressed(A, f, P)
        check(sum(map(tr, H.values())) == 2 * hi)
        check(psd(sub(add(*A.values()), add(*H.values()))))
        # The other original bit becomes fully light on this substate.
        for D in bins(H, lambda a, b: a ^ b ^ f(a, b)):
            check(D == scale(hi / 2, I) and psd(sub(scale(Q(1, 4), I), D)))
    check(bins(A, lambda a, b: a ^ b) == (scale(Q(1, 4), I),) * 2)
    check(mm(proj(X, 0), proj(Z, 0)) != mm(proj(Z, 0), proj(X, 0)))


def mul(x, y):
    # GF(4), basis 1,z with z^2=z+1
    return (x if y & 1 else 0) ^ ((((x << 1) & 3) ^ (3 if x & 2 else 0)) if y & 2 else 0)


def ev(row, x):
    a = 0
    for z in reversed(row):
        a = mul(a, x) ^ z
    return a


F4 = tuple(range(4))


def moments():
    words = list(product(F4, repeat=4))
    ys = [tuple(ev(w, a) for a in F4) for w in words]
    check(len(set(ys)) == 256)
    for k in (1, 2, 3, 4):
        for cols in combinations(F4, k):
            c = Counter(tuple(y[i] for i in cols) for y in ys)
            check(len(c) == 4**k and set(c.values()) == {4 ** (4 - k)})
    A = ((1, 0), (0, -1))
    B = ((0, 1), (1, 0))
    C = (A, scale(-1, A), B, scale(-1, B))
    check(mm(A, B) != mm(B, A))
    fourth = O
    for y in ys:
        S = add(*(C[z] for z in y))
        T = mm(S, S)
        fourth = add(fourth, mm(T, T))
    # Four equal indices, and six orders per unordered pair of seeds.
    # The alternating ordering has mean zero here.
    alt = add(*(mm(mm(mm(X, Y), X), Y) for X, Y in product(C, repeat=2)))
    check(alt == O and fourth == scale(256 * (4 + 24), I))
    # For a two-word frequency the transpose polynomial must start at z^1.
    for v in product(F4, repeat=2):
        if any(v):
            check(max(Counter(mul(a, ev(v, a)) for a in F4).values()) <= 2)
    check(len(set(ev((1, 0), a) for a in F4)) == 1)
    # One finite somewhere-random list on 4 bits: two independent bits
    # per row, determined by a common trace multiplier on two field words.
    masks = [a for a in F4 if a]
    bins = [[(mul(w[0], a) >> 1, mul(w[1], a) >> 1) for w in product(F4, repeat=2)] for a in masks]
    worst = 4
    for S in combinations(range(16), 4):
        best = 0
        for row in bins:
            c = Counter(row[i] for i in S)
            best = max(best, sum(t for t in c.values() if t <= 1))
        worst = min(worst, best)
    check(worst == 0)  # equality case: product of two identical two-point sets
    # Adding all binary projections fixes that instance and every 4-set.
    parity = [[bin(i & v).count("1") % 2 for i in range(16)] for v in range(1, 16)]
    for S in combinations(range(16), 4):
        check(any(sum(row[i] for i in S) == 2 for row in parity))


def coherent_hash():
    # Nonorthogonal coordinate system, Gram matrix [[1,c],[c,1]].
    # The two basis vectors have rational cosine c. The choice makes all
    # eigenvalue square roots of S+tau I on collision rational.
    a = Q(65, 64)
    tau = a * a - 1
    c = a * a * Q(4 * 5 * (25 - 1), (25 + 1) ** 2)
    G = ((1, c), (c, 1))
    P = ((1, c), (0, 0))
    R = ((0, 0), (c, 1))

    def star(A):
        return mm(mm(inverse(G), trans(A)), G)

    def positive(A):
        return psd(mm(G, A))

    check(0 < c < 1 and P == star(P) and R == star(R))
    check(mm(P, P) == P and mm(R, R) == R and mm(P, R) != mm(R, P))
    S = add(P, R)
    plus = scale(Q(1, 2), ((1, 1), (1, 1)))
    minus = sub(I, plus)
    hi, lo = a * Q(34, 26), a * Q(14, 26)
    check(hi**2 == 1 + c + tau and lo**2 == 1 - c + tau)
    H = add(scale(1 / hi, plus), scale(1 / lo, minus))
    check(positive(H) and mm(mm(H, H), add(S, scale(tau, I))) == I)
    coll = Q(1, 4096)

    def collision_frequency(bits):
        # Evaluate all binary matrices with one input column on two
        # different inputs. The denominator is the actual sample size.
        images = [(0, z) for z in range(1 << bits)]
        return Q(sum(a == b for a, b in images), len(images))

    measured = collision_frequency(12)
    check(measured == coll and collision_frequency(11) != coll)
    check(measured != Q(3, 4096))
    bound = 4 * (tau + coll + coll / tau)
    check(bound < Q(1, 4))

    def reps(T, U):
        return ((1 - coll, (scale(1 / a, T), O)), (coll, (mm(T, H), mm(U, H))))

    def msum(K):
        return add(*(mm(star(x), x) for x in K))

    def diff2(K, target):
        return msum(tuple(sub(k, h) for k, h in zip(K, target)))

    for T, U in ((P, R), (R, P)):
        single = other = O
        for prob, K in reps(T, U):
            M = msum(K)
            check(positive(M) and positive(sub(I, M)))
            if prob == coll:
                check(M == mm(S, inverse(add(S, scale(tau, I)))))
            single = add(single, scale(prob, diff2(K, (T, O))))
            other = add(other, scale(prob, mm(sub(M, T), sub(M, T))))
        for err in (single, other):
            check(positive(err) and positive(sub(scale(bound, I), err)))
        seq = O
        for (p, K), (q, V) in product(reps(T, U), reps(U, T)):
            paths = tuple(mm(b, a) for a, b in product(K, V))
            seq = add(seq, scale(p * q, diff2(paths, (mm(U, T), O, O, O))))
        check(positive(seq) and positive(sub(scale(4 * bound, I), seq)))
        removed = (sub(I, T), mm(sub(I, U), T), mm(U, T))
        check(add(*removed) == I and msum(removed) == I)
        # After a noncommuting final effect, naive probability addition fails.
        check(msum(tuple(mm(U, L) for L in removed)) != U)


def cutoff_identities():
    # Compute the integrals in (3d)-(3g) at rational powers.
    # z is chosen so z^eps and z^beta are rational.
    for k in (2, 3, 5, 12, 32):
        ep = Q(1, k)
        be = 2 - ep
        K = be * ep / 2
        atom = be / 2
        for x in (Q(1, 4), Q(4, 5), Q(1)):
            z = x**k
            powb = x ** (2 * k - 1)
            one = K * powb / be
            tail = K * (1 / x - 1) / ep
            mid = K * (1 - x ** (k - 1)) / (1 - ep)
            check(one + z * z * (tail + atom) == powb)
            check(one + z * (mid + atom) == (be * z - ep * powb) / (2 * (be - 1)))
            check(K * z * x ** (k - 1) / (1 - ep) - one == ep * powb / (2 * (be - 1)))
            check(K / (1 - ep) + atom <= 2)
        check(4 * K / ep**2 + atom / ep <= 16 / ep)
    ep = Q(1, 1 << 224)
    rho = Q(1, 1 << 100)
    check(256 * ep / rho == Q(1, 1 << 116))
    check((1 + rho) / (1 - 256 * ep / rho) < 1 + Q(1, 1 << 96))
    # A noncommuting finite check of the resolvent removal inequality.
    for a, b in ((1, 9), (2, 11), (10, 30)):
        A = ((a, 0), (0, b))
        for B in (((5, 2), (2, 6)), ((4, -6), (-6, 9)), ((150, 12), (12, 1))):
            check(psd(B) and mm(A, B) != mm(B, A))
            for v in (Q(1, 2), Q(a), Q(5), Q(b), Q(b + 1)):
                L = ((a * int(a <= v), 0), (0, b * int(b <= v)))
                C = add(B, scale(v, I))
                rankhi = int(a > v) + int(b > v)
                lhs = tr(mm(A, inverse(add(C, A))))
                rhs = tr(mm(L, inverse(C))) - rankhi - tr(mm(L, L)) / v**2
                check(lhs >= rhs)


def hash_geometry():
    # Diagonal F0 and two noncommuting word blocks. Spectral
    # decompositions have rational eigenvalues and projectors.
    # Check the projected norm bound and the adjoint tail
    # identity exactly, using rational 2^(-rt).
    P = scale(Q(1, 25), ((9, 12), (12, 16)))
    R = scale(Q(1, 25), ((9, -12), (-12, 16)))
    E = ((1, 0), (0, 0))
    # A+B: pick A,B=small I + large P,R and normalize.
    A = scale(Q(1, 10), add(I, scale(3, P)))
    B = scale(Q(1, 10), add(I, scale(3, R)))
    F = add(A, B)
    check(tr(F) == 1 and F[1][0] == 0 and mm(A, B) != mm(B, A))
    # This scalar addition tests nested cuts. rotated_merge separately
    # exercises the signed cross term with a change of eigenbasis.
    C = scale(Q(1, 5), I)
    # Merge A and C, leaving B separate. The common scalar
    # normalization cancels in each spectral threshold.
    T = add(F, C)
    for z in (Q(1), Q(3, 4), Q(1, 2), Q(1, 4), Q(1, 8)):
        p = pp = sq = cross = 0
        for M, proj, lo, hi, projout, loout, hiout in (
            (A, P, Q(1, 10), Q(4, 10), P, Q(3, 10), Q(6, 10)),
            (B, R, Q(1, 10), Q(4, 10), R, Q(1, 10), Q(4, 10)),
            (C, P, Q(2, 10), Q(2, 10), P, Q(3, 10), Q(6, 10)),
        ):
            for f, G in ((T[0][0], E), (T[1][1], sub(I, E))):
                lim = f * z
                L = add(scale(int(lo < lim), sub(I, proj)), scale(int(hi < lim), proj))
                U = add(scale(int(loout < lim), sub(I, projout)), scale(int(hiout < lim), projout))

                def inner(V, W):
                    return tr(mm(G, mm(V, mm(M, W))))

                p += inner(L, L)
                pp += inner(U, U)
                sq += inner(sub(L, U), sub(L, U))
                cross += inner(U, sub(I, L))
                check(psd(sub(scale(lim, I), mm(U, mm(M, U)))))
        check(sq == p - pp + 2 * cross and sq >= 0 and cross == 0)


def cutoff_chain():
    # Exact spectral multipliers in a basis with Gram matrix diag(1,2).
    # Two two-bit labels. Before normalization, the register density
    # has spectrum 8,4. Its three first-word blocks need not commute.
    E = ((1, 0), (0, 0))
    G = ((1, 0), (0, 2))

    def star(X):
        return mm(mm(inverse(G), trans(X)), G)

    P = scale(Q(1, 3), ((2, 2), (1, 1)))
    R = scale(Q(1, 3), ((2, -2), (-1, 1)))
    check(P == star(P) == mm(P, P) and R == star(R) == mm(R, R))
    check(mm(P, R) != mm(R, P))
    F = [(3, E), (2, sub(I, E))]

    def dens(D):
        return add(*(scale(1 << k, V) for k, V in D))

    def act(left, right, cap):
        # Left action on the amplitude, before normalization by length.
        return add(
            *(
                scale(a - b if cap is None else min(cap, max(0, a - b)), mm(V, W))
                for a, V in left
                for b, W in right
            )
        )

    def norm(X, D):
        return tr(mm(mm(star(X), X), dens(D)))

    def moment(left, right, cap):
        return sum(
            (1 << b) * (min(cap, max(0, a - b))) ** 2 * tr(mm(V, W))
            for a, V in left
            for b, W in right
        )

    children = []
    for V in (P, R):
        A = [(2, V), (0, sub(I, V))]
        B = [[(0, V), (0, sub(I, V))]] + 3 * [[(0, V)]]
        children.append((A, B))
    children.append(([(1, E)], [[(1, E)]]))
    check(add(*(dens(A) for A, _ in children)) == dens(F))
    discrepancy = Q(0)
    for A, blocks in children:
        check(add(*(dens(B) for B in blocks)) == dens(A))
        for B in blocks:
            X, Y, Z = act(F, A, None), act(A, B, None), act(F, B, None)
            check(norm(sub(add(X, Y), Z), B) == 0)
            X, Y, Z = act(F, A, 1), act(A, B, 1), act(F, B, 2)
            discrepancy += norm(sub(add(X, Y), Z), B)
            check(norm(Z, B) == moment(F, B, 2))
            check(norm(Y, B) == moment(A, B, 1))
        check(norm(act(F, A, 1), A) == moment(F, A, 1))
    check(discrepancy > 0)


def project(a, b):
    return scale(Q(1, a * a + b * b), ((a * a, a * b), (a * b, b * b)))


def ordered_products():
    P, R, T = project(1, 0), project(0, 1), project(3, 4)
    check(mm(P, R) == O and mm(P, T) != mm(T, P))
    check(mm(P, mm(T, R)) == ((0, Q(12, 25)), (0, 0)))
    # Include sub-POVMs and unsharp effects. Sum over the honest answers.
    tests = (
        (P, R),
        (T, sub(I, T)),
        (scale(Q(1, 3), P), scale(Q(1, 2), T)),
        (scale(Q(1, 5), I), scale(Q(4, 5), R)),
    )
    for l in (1, 2, 3, 4):
        total = O
        for seq in product(*tests[:l]):
            W = I
            for V in seq:
                W = mm(W, V)
            total = add(total, mm(trans(W), W))
        check(psd(total) and psd(sub(I, total)))
        check((total == I) == (l <= 2))
    # For pure Schmidt rank d the dephasing comparison is sharp on
    # the maximally entangled projector, in the span of the paired basis.
    for d in (2, 3, 5):
        pure = tuple((Q(1, d),) * d for _ in range(d))
        diag = scale(Q(1, d), identity(d))
        check(psd(sub(scale(d, diag), pure)))
        check(not psd(sub(scale(d - 1, diag), pure)))


def finite_game():
    # Two honest bits. Four steered states, sum over x' equal to I/2
    # for every x. The first query measurements are incompatible.
    V = tuple(project(a, b) for a, b in ((1, 0), (3, 4), (4, 3), (5, 12)))
    D = {}
    for x in range(4):
        D[x, 0] = scale(Q(1, 2), V[x])
        D[x, 1] = scale(Q(1, 2), sub(I, V[x]))
    vertices = tuple(product(range(2), repeat=2))
    totals = Counter()
    # The changed answer is one bit x' for both changed labels. Honest
    # answer is x_t. This is a toy test of B1, not the field construction.
    second_moment = p = fourth = sumsq = Q(0)
    for (x, xp), D0 in D.items():
        check(psd(D0) and add(D[x, 0], D[x, 1]) == scale(Q(1, 2), I))
        effects = {}
        for t, u in vertices:
            W = V[t] if u == 0 else sub(I, V[t])
            effects[t, u] = W if (xp ^ u) == ((x >> t) & 1) else O
        A = scale(Q(1, 2), add(*effects.values()))
        check(psd(A) and psd(sub(I, A)))
        A2 = mm(A, A)

        def mean(W):
            return tr(mm(D0, W)) / 4

        p += mean(A)
        second_moment += mean(A2)
        fourth += mean(mm(A2, A2))
        for l in (1, 2, 3, 4):
            for ix in product(vertices, repeat=l):
                W = I
                for i in ix:
                    W = mm(W, effects[i])
                norm2 = mean(mm(trans(W), W))
                totals[ix] += norm2
                if l == 2:
                    sumsq += norm2
    check(0 < p < 1 and fourth >= second_moment**2 >= p**4)
    check(sumsq <= 4 * p)
    for ix, z in totals.items():
        check(0 <= z <= Q(2, 2 ** len({i[0] for i in ix})))
        if any(a[0] == b[0] and a != b for a, b in zip(ix, ix[1:])):
            check(z == 0)


def address_dimension(mask):
    bmask = 0b011011
    return min(3, min(2, bin((mask & bmask)).count("1")) + bin((mask & ~bmask)).count("1"))


def submasks(mask):
    s = mask
    while s:
        yield s
        s = (s - 1) & mask
    yield 0


def kernel_test():
    q = 16
    N = q**3
    masks = tuple(range(64))

    def project_to(row, mask):
        return tuple(x for i, x in enumerate(row) if (mask >> i) & 1)

    def same(row, other):
        return sum(1 << i for i, (a, b) in enumerate(zip(row, other)) if a == b)

    def regular(c):
        return [
            addresses(c, (i, j, k))
            for i, j, k in product(range(q), range(1, q), range(q))
            if k not in (0, 1, c)
        ]

    honest, changed = regular(2), regular(6)
    dim = [address_dimension(m) for m in masks]
    D = [16 ** bin(m).count("1") * q ** dim[m] for m in masks]
    for rows in (honest, changed):
        for m in masks:
            # Keep one full tuple for each feasible m-projection.
            reps = {project_to(r, m): r for r in rows}
            bound = 0
            for t in submasks(m):
                count = Counter(project_to(r, t) for r in reps.values())
                check(max(count.values()) <= q ** (dim[m] - dim[t]))
                if t != m:
                    bound += D[t] * q ** (dim[m] - dim[t])
            check(bound < D[m])
    # C_S evaluated at the pair of projected rows. Only their equality
    # mask matters. Check inversion for all 4096 pairs of masks.
    for e in masks:
        C = [
            sum(
                (-1) ** (bin(s).count("1") - bin(t).count("1")) * D[t]
                for t in submasks(s)
                if (e & t) == t
            )
            for s in masks
        ]
        for f in masks:
            check(sum(C[s] for s in submasks(f)) == D[f] * int((e & f) == f))
    # Pick small disjoint parts to test the actual tensor witness on
    # the 16-element field. Larger asymptotic sizes are proved on paper.
    V = [honest[j::379][:4] for j in (0, 1)]
    U = [[], []]
    for r in changed:
        if all(same(r, t) == 0 for t in U[0] + U[1]):
            U[int(len(U[0]) == 4)].append(r)
        if len(U[1]) == 4:
            break
    check(len(set(V[0] + V[1])) == 8 and len(U[1]) == 4)

    def block(Vi, Ui):
        deg = {u: sum(D[same(u, w)] for w in changed if w != u) for u in Ui}
        check(max(deg.values()) + D[63] <= 2 * 17**6 * N)

        def entry(a, b):
            t, u = a
            v, w = b
            E = same(u, w)
            value = D[E] * int((same(t, v) & E) == E)
            if t == v:
                value += deg[u] if u == w else -D[E]
            return value

        words = list(product(Vi, Ui))
        W = tuple(tuple(entry(a, b) for b in words) for a in words)
        check(psd(W) and sum(map(sum, W)) > tr(W))
        nz = []
        for i, j in product(range(len(W)), repeat=2):
            check(W[i][j] >= 0)
            if W[i][j]:
                nz.append((words[i], words[j]))
        return nz

    cells = [block(*p) for p in zip(V, U)]
    for (i, k), (j, l) in product(*cells):
        word = (j, i, k, l)
        for (a, x), (b, y) in combinations(word, 2):
            check(a != b or x == y)
            check(same(x, y) & ~same(a, b) == 0)


def dyadic_profiles():
    # B8 uses full-domain fiber sizes even inside the retained class.
    # Test the extension estimate with nonuniform and repeated rows.
    for d, h in product((1, 2, 3, 6, 12, 31), (1, 2, 3, 7)):
        D = 8 * d
        check(2 * ((1 + Q(1, D)) ** d - 1) < 1)
        check(Q(d * 2 * h * (2 * h - 1), 2 * 4 * h * h * d) < Q(1, 2))
        check(Q(1, 2 * (6 * h) ** h) >= Q(1, (12 * h) ** h))
    for n in (31, 64, 127, 503):
        rows = [(v % 11, (v * v % 19) // 3, (v // 7) % 13) for v in range(n)]
        masks = range(8)

        def key(r, m):
            return tuple(x for i, x in enumerate(r) if (m >> i) & 1)

        counts = [Counter(key(r, m) for r in rows) for m in masks]
        classes = {}
        for r in rows:
            profile = tuple(1 << (counts[m][key(r, m)].bit_length() - 1) for m in masks)
            classes.setdefault(profile, []).append(r)
        for profile, part in classes.items():
            for m in masks:
                reps = {key(r, m): r for r in part}
                check(max(Counter(key(r, m) for r in part).values()) < 2 * profile[m])
                for t in submasks(m):
                    multiplicity = Counter(key(r, t) for r in reps.values())
                    check(max(multiplicity.values()) * profile[m] < 2 * profile[t])


def walk_count():
    # A nontrivial partial table on a Frobenius graph. Check the two
    # counting injections and the equality forced by the honest slopes.
    F = range(16)

    def sq(x):
        return field_product(x, x)

    c = 2
    other = sq(c)
    A = tuple(range(1, 12))
    B = tuple(range(1, 13))
    E = {(a, b) for a in A for b in B if (a + 3 * b) % 5}
    starts = {}
    paths = Counter()
    for x, y in product(A, repeat=2):
        starts.setdefault(x ^ y, (x, y))
    for diff, (a, end) in starts.items():
        for b, pivot, d in product(B, A, B):
            if all(x in E for x in ((a, b), (pivot, b), (pivot, d), (end, d))):
                sums = (a ^ b, pivot ^ b, pivot ^ d, end ^ d)
                paths[sums] += 1
                check(sums[0] ^ sums[1] ^ sums[2] ^ sums[3] == diff)
    check(max(paths.values()) == 1 and len(paths) > 1000)
    for z in range(1, 16):
        for a, b in E:
            check(sq(a ^ field_product(z, b)) == sq(a) ^ field_product(sq(z), sq(b)))
        fixed = {}
        for a, b in product(A, B):
            fixed.setdefault(a ^ field_product(z, b), (a, b))
        triplets = {
            (a ^ x, x ^ field_product(z, y), field_product(z, b ^ y))
            for a, b in fixed.values()
            for x, y in E
        }
        check(len(triplets) == len(fixed) * len(E))

    def sumslope(z):
        return {
            (a ^ field_product(c, b), sq(a) ^ field_product(z, sq(b)))
            for a, b in product(F, repeat=2)
        }

    check(len(sumslope(other)) == 16)
    check(all(len(sumslope(z)) == 16**2 for z in F if z != other))


def merger():
    # Compare values and local disclosure order at toy widths. The trace
    # ends when each parent has been computed. It does not model freshness.
    def grow(X, z):
        return tuple(ev(X[i : i + 3], z) for i in range(0, 12, 3))

    def leaf(X, U, g):
        V = ev(X, U[0])
        t0 = ev(U, V)
        t1 = ev(U, ev(X, t0))
        return grow(X, (t0, t1)[g])

    def merge(X, U, A, B):
        return grow(X, ev(U, ev(B, ev(U, A[0]))))

    def level(X, Y, U):
        return grow(Y, ev(X, U[0]))

    def doubled(g):
        return tuple(k for v in g for k in (v, 1 - v))

    def run(X, Y, z):
        Z = grow(X, Y[0])
        U = grow(Y, Z[0])
        table = [tuple(leaf(X, U, g) for g in doubled(z))]
        pools = [U]
        while len(table[-1]) > 1:
            U = level(X, Y, U)
            pools.append(U)
            a = table[-1]
            table.append(tuple(merge(X, U, a[i], a[i + 1]) for i in range(0, len(a), 2)))
        return table, pools

    tests = [
        (
            tuple((i * i + 3 * i + u + (i % 3) * v) % 4 for i in range(12)),
            tuple((i + (i // 2) * v + 2 * u) % 4 for i in range(12)),
        )
        for u, v in product(F4, repeat=2)
    ]
    advice = list(product((0, 1), repeat=3))
    # Pad to 4 bits, so that the complete tree has 8 leaves.
    advice = [g + (0,) for g in advice]

    # Keep values and permissible views separate. Every instruction executes
    # on its owner's store. A send copies one registered value to its peer.
    # Readiness checks below concern disclosure order, even when two values
    # accidentally agree. They are independent of the circuit evaluator run().
    class Early(Exception):
        pass

    counts = Counter()

    def replay(case, left, right, trace, withheld):
        views = {"A": dict(left), "B": dict(right)}
        log = []
        for event in trace:
            who, name, *source = event.split()
            local = views[who]
            peer = views["B" if who == "A" else "A"]
            if source:
                op, *args = source
                vals = [local[arg] for arg in args]
                fn = {"eval": ev, "grow": grow, "prefix": lambda a: a[0]}[op]
                check(name not in local)
                local[name] = fn(*vals)
            else:
                check(name in local and name not in peer)
                need = withheld.get(name, ())
                required_view = peer if name in ("ap", "Bp") else local
                if not all(token in required_view for token in need):
                    raise Early(name)
                peer[name] = local[name]
                log.append((who, name, frozenset(views["A"]), frozenset(views["B"])))
        check(views["B"]["prime"] == views["A"]["prime"])
        check("honest" in views["A"] and "honest" not in views["B"])
        at = {name: (a, b) for _, name, a, b in log}
        check("prime" in at["T"][1])
        if case == "left":
            check("ap" in at["a"][1] and "dp" in at["a"][0] and "ep" in at["d"][1])
        if case == "right":
            check("Bp" not in at["a"][1] and "d" in at["Bp"][1])
        return views["A"]["honest"], views["B"]["prime"]

    def exercise(case, left, right, steps, gates, early, before, expected):
        trace = steps.split("|")
        check(replay(case, left, right, trace, gates) == expected)
        counts[case] += 1
        # Move a locally available transmission across a conditioning boundary.
        trace.remove(early)
        trace.insert(trace.index(before), early)
        try:
            replay(case, left, right, trace, gates)
        except Early as err:
            check(err.args == (early.split()[1],))
            counts["rejected"] += 1
        else:
            raise ArithmeticError("accepted premature disclosure")

    for i, (X, Y) in enumerate(tests):
        Xp, Yp = tests[(3 * i + 1) % len(tests)]
        for g, gp in product(advice, repeat=2):
            if g == gp:
                continue
            j = next(
                k for k, (a, b) in enumerate(zip(doubled(g), doubled(gp))) if (a, b) == (1, 0)
            )
            old, U = run(X, Y, g)
            new, Up = run(Xp, Yp, gp)
            exercise(
                "leaf",
                dict(X=X, Xp=Xp),
                dict(U=U[0], Up=Up[0]),
                "B u prefix U|B u|A V eval X u|B up prefix Up|B up|A Vp eval Xp up|"
                "A V|B t0 eval U V|A Vp|B tp eval Up Vp|B t0|A b eval X t0|"
                "B tp|A prime grow Xp tp|A b|B T eval U b|A prime|B T|A honest grow X T",
                {"T": ("prime",), "b": ("tp",), "t0": ("Vp",)},
                "B T",
                "A prime",
                (old[0][j], new[0][j]),
            )
            for k in range(1, len(U)):
                j, side = divmod(j, 2)
                A, B = old[k - 1][2 * j : 2 * j + 2]
                Ap, Bp = new[k - 1][2 * j : 2 * j + 2]
                left = dict(X=X, Xp=Xp, A=A, Ap=Ap, B=B, Bp=Bp)
                right = dict(U=U[k], Up=Up[k])
                start = (
                    "B u prefix U|B u|B up prefix Up|B up|A V eval X u|"
                    "A Vp eval Xp up|A a prefix A|A ap prefix Ap|"
                )
                end = (
                    "B tp|A prime grow Xp tp|A e|B T eval U e|A prime|A V|A Vp|"
                    "B T|A honest grow X T"
                )
                gates = {"T": ("prime", "V", "Vp"), "e": ("tp",)}
                if side == 0:
                    middle = (
                        "A ap|B dp eval Up ap|B dp|A a|B d eval U a|A ep eval Bp dp|"
                        "A ep|B d|A e eval B d|B tp eval Up ep|"
                    )
                    gates.update(a=("dp",), d=("ep",))
                    exercise(
                        "left",
                        left,
                        right,
                        start + middle + end,
                        gates,
                        "A a",
                        "B dp",
                        (old[k][j], new[k][j]),
                    )
                else:
                    middle = (
                        "A a|B d eval U a|A ap|A Bp|B dp eval Up ap|B ep eval Bp dp|"
                        "B tp eval Up ep|B d|A e eval B d|"
                    )
                    gates.update(ap=("d",), Bp=("d",))
                    exercise(
                        "right",
                        left,
                        right,
                        start + middle + end,
                        gates,
                        "A Bp",
                        "B d eval U a",
                        (old[k][j], new[k][j]),
                    )
    check(counts == {"leaf": 896, "left": 1856, "right": 832, "rejected": 3584})
    print("Ordered transmissions", dict(counts))


def hardy():
    # b=1 on [1/4,1]. With epsilon=1/2 and q=y^2 the primitive
    # is y^2-1/4 for y>=1/2. Integrate the resulting Laurent monomials.
    def integral(terms):
        return sum(c * (1 - Q(1, 2) ** (j + 1)) / (j + 1) for j, c in terms)

    poly = [(2, 1), (0, -Q(1, 4))]
    lhs = integral([(i + j - 2, 2 * a * b) for i, a in poly for j, b in poly])
    rhs = integral([(2, 2)])
    check((lhs, rhs) == (Q(5, 24), Q(7, 12)) and 0 < lhs < 16 * rhs)
    check(integral([(i + j - 2, 2 * a * b) for i, a in poly for j, b in poly if i == j]) != lhs)


def rotated_merge():
    # Derive the low spectral projectors from the matrices. A and C
    # are rank one. The merged low line is different from both.
    A = scale(Q(3, 10), project(1, 0))
    C = scale(Q(3, 10), project(3, 4))
    B = sub(scale(Q(1, 2), I), add(A, C))

    def low(X, lo, hi):
        check(0 <= lo < Q(1, 4) < hi)
        P = scale(1 / (hi - lo), sub(scale(hi, I), X))
        check(mm(P, P) == P and trans(P) == P and tr(P) == 1)
        check(mm(X, P) == scale(lo, P))
        return P

    merged = low(add(A, C), Q(3, 25), Q(12, 25))
    keep = low(B, Q(1, 50), Q(19, 50))
    check(all(mm(X, merged) != mm(merged, X) for X in (A, C)))
    old = new = error = cross = 0
    for M, L, U in (
        (A, low(A, 0, Q(3, 10)), merged),
        (B, keep, keep),
        (C, low(C, 0, Q(3, 10)), merged),
    ):

        def form(P, R):
            return tr(mm(P, mm(M, R)))

        old += form(L, L)
        new += form(U, U)
        error += form(sub(L, U), sub(L, U))
        cross += form(U, sub(I, L))
    check((old, new, error, cross) == (Q(1, 50), Q(7, 50), Q(3, 25), Q(3, 25)))
    check(error == old - new + 2 * cross and error != old - new)


def resource_margin():
    # Use ordinary integers near floor changes. The height and t0 are
    # factored out to isolate losses from the two downward roundings.
    for G in (100, 121, 144, 289):
        den = 2**1024 * G**3
        for r in (2**115, 2**127):
            for n in (8 * r * den, 9 * r * den + 1, 16 * r * den - 1, 16 * r * den):
                budget = n // den
                block = 1 << ((budget // 8).bit_length() - 1)
                seed = block // (1 << 114)
                check(Q(n, 2**1132 * G**3) <= 2048 * seed)
                if n == 16 * r * den - 1:
                    check(Q(n, 2**1130 * G**3) > 2048 * seed)
                steps = max(0, clog((8 * budget + seed - 1) // seed))
                check(steps <= 122 and seed << steps >= 8 * budget > seed << (steps - 1))
    # Check how much the restriction on the initial state costs on
    # positive effects. An idle purification is not counted.
    for seed in (1, 2, 8):
        # The smaller surrogate M=4096s in the second summand
        # increases the error relative to the actual M=2^40 s.
        sep = Q(1, 2 ** (4096 * seed)) + Q(1, 2 ** (58 * 4096 * seed))
        check(2 ** (2048 * seed) * sep <= Q(1, 2 ** (31 * seed)) < 2 ** (4096 * seed) * sep)


def normalized_marginal():
    # X is private, K=X, F=1. Encrypt a fixed bit by one-time pad.
    # The observable joint law is restored after selection. Keeping X
    # would separate the two experiments, even with total mass one.
    def law(fresh):
        out = Counter()
        for x, k, c in product(range(2), repeat=3):
            mass = Q(1, 8) if fresh else Q(int(x == k), 4)
            out[x, k, c] += mass * 2 * int(c == k)
        return out

    real, ideal = law(False), law(True)

    def retain(a):
        return {(k, c): sum(a[x, k, c] for x in range(2)) for k, c in product(range(2), repeat=2)}

    check(sum(real.values()) == sum(ideal.values()) == 1 and retain(real) == retain(ideal))
    check(
        [sum(a[x, x, c] for x, c in product(range(2), repeat=2)) for a in (real, ideal)]
        == [1, Q(1, 2)]
    )
    # An auxiliary event C=X distinguishes global from restricted mass.
    # It is a selection example, separate from the F=1 marginal check.
    before = Q(sum(int(c == x) for x, c in product(range(2), repeat=2)), 4)
    after = sum(real[x, k, x] for x, k in product(range(2), repeat=2))
    check(before == Q(1, 2) and after == 1)


def prefix_pruning():
    # Each row of these two 4-bit functions is restricted by 3 leading bits.
    # The integer cutoff is m-gamma*m=3. Remaining support >= 2^h.
    n, h, m, g, D, c = 13, 5, 4, 1, 2, 3
    check((1 << (n - D * c)) * (1 - Q(D * (1 << g), 1 << c)) >= (1 << h))
    rows = [
        lambda x: (x & 14) | int(x < 128 and x % 2 == 0),
        lambda x: ((x >> 3) & 14) | int(128 <= x < 256 and x % 2 == 0),
    ]

    def code(x):
        return tuple(f(x) >> (m - c) for f in rows)

    counts = Counter(code(x) for x in range(1 << n))
    key = max(counts, key=counts.get)
    S = [x for x in range(1 << n) if code(x) == key]
    start = len(S)
    while True:
        drop = None
        for f in rows:
            for z, k in Counter(f(x) for x in S).items():
                if (k << (m - g)) <= start:
                    drop = (f, z)
                    break
            if drop:
                break
        if not drop:
            break
        f, z = drop
        S = [x for x in S if f(x) != z]
    check(len(S) == start - 2 and len(S) >= (1 << h))
    for f in rows:
        check(all(k * (1 << (m - g)) > len(S) for k in Counter(f(x) for x in S).values()))


def operator_family(radix):
    # Certified rational enclosures. Work with base-two log spectra,
    # never materializing 2^a for the largest exponents.
    def atan_inv(m):
        x = Q(1, m)
        n = 64
        val = sum((-1) ** i * x ** (2 * i + 1) / (2 * i + 1) for i in range(n))
        return val, val + x ** (2 * n + 1) / (2 * n + 1)

    al, au = atan_inv(5)
    bl, bu = atan_inv(239)
    pl, pu = 16 * al - 4 * bu, 16 * au - 4 * bl
    # ln 2 = 2 atanh(1/3).
    l2 = sum(Q(2, 3 ** (2 * i + 1) * (2 * i + 1)) for i in range(96))
    u2 = l2 + Q(3, 3**193)
    check(3 < pl < pu < Q(22, 7) and 0 < l2 < u2 < 1)
    check(max(pu - pl, u2 - l2) < Q(1, 10**88))

    def apply(v, c, s):
        y = [Q(0)] * (1 + len(v))
        h = Q(0)
        for i in reversed(range(len(v))):
            y[i + 1] = c * v[i] - s * h
            h = s * v[i] + c * h
        y[0] = h
        return tuple(y)

    def sqbounds(l, u):
        check(l <= u)
        return (min(l * l, u * u) if l * u > 0 else 0, max(l * l, u * u))

    def report_nearest_lower(x):
        t = int(x * 10**12)
        return "%d.%012d" % divmod(t, 10**12)

    print("Log-scale ratio", radix, "/ output dimension / log2(max eigenvalue) / lower bound")
    for J in range(1, 16):
        z = Q(1, 16 * J)
        c, s = (1 - z * z) / (1 + z * z), 2 * z / (1 + z * z)
        check(c * c + s * s == 1 and c**J >= Q(127, 128))
        T = trans(tuple(apply(v, c, s) for v in identity(J)))
        check(mm(trans(T), T) == identity(J))
        # Each cumulative tail difference is the rank-one outer
        # product of the transfer coefficients. This proves the order.
        for j in range(J):
            h = tuple(s * c ** (i - j) if i >= j else Q(0) for i in range(J))
            lhs = sub(
                mm(trans(identity(J)[j:]), identity(J)[j:]), mm(trans(T[j + 1 :]), T[j + 1 :])
            )
            check(lhs == mm(trans((h,)), (h,)))
        # The same v up to a common scale as in (A).
        v = tuple(Q(1, radix**i) for i in range(J))
        y = apply(v, c, s)
        a = tuple(128 * radix**i for i in range(J))
        lo, hi = [Q(0)], [Q(0)]
        slo, shi = [Q(0)], [Q(0)]
        for k in a:
            # Alternating series for ln(1+u) and f2(u). Capping
            # tiny u at 2^-384 bounds all discarded tails.
            u = Q(1, 1 << min(k, 384))
            w = u if k <= 384 else Q(0)
            lo.append(k * l2 + w - w * w / 2)
            hi.append(k * u2 + u)
            slo.append((k * l2) ** 2 + pl**2 / 3 - 2 * u)
            shi.append((k * u2) ** 2 + pu**2 / 3 - 2 * w + w * w / 2)
        nl = nu = dl = du = Q(0)
        for i, row in enumerate(T):
            l = u = Q(0)
            for j, r in enumerate(row):
                coef = r * v[j]
                l += coef * (lo[j + 1] if coef >= 0 else hi[j + 1])
                u += coef * (hi[j + 1] if coef >= 0 else lo[j + 1])
            l -= y[i] * (hi[i] if y[i] >= 0 else lo[i])
            u -= y[i] * (lo[i] if y[i] >= 0 else hi[i])
            aa, bb = sqbounds(l, u)
            nl += aa
            nu += bb
            if i:
                h = sum(s * c ** (j + 1 - i) * v[j] for j in range(i - 1, J))
                dl += (slo[i] - shi[i - 1]) * h * h
                du += (shi[i] - slo[i - 1]) * h * h
        check(dl > 0 and du >= dl and nl > 0)
        lower, upper = nl / du, nu / dl
        check(upper - lower < Q(1, 10**65))
        check(lower > Q(49, 100) * J)
        if J in (1, 2, 3, 4, 7, 11, 15):
            print(J + 1, a[-1], report_nearest_lower(lower))
    check(J == 15 and len(T) == 16 and len(T[0]) == 15)
    if radix == 4:
        check(lower > Q(932989985, 100000000) and upper < Q(933, 100))
    else:
        check(radix == 8 and lower > Q(118652, 10000) and upper < Q(118653, 10000))
    # Complete by allowing an incoming carry on the last rotation.
    last = (c**J,) + tuple(-s * c ** (J - j) for j in range(1, J + 1))
    unitary = tuple(row + (entry,) for row, entry in zip(T, last))
    check(mm(trans(unitary), unitary) == identity(J + 1))
    for j in range(J):
        h = tuple(s * c ** (i - j) if i >= j else Q(0) for i in range(J)) + (c ** (J - j),)
        tail = identity(J + 1)[j:]
        diff = sub(mm(trans(tail), tail), mm(trans(unitary[j + 1 :]), unitary[j + 1 :]))
        check(diff == mm(trans((h,)), (h,)))


def operator_witnesses():
    for spacing in (4, 8):
        operator_family(spacing)


def two_query():
    # Toy family: L_r(A,B)=A+rB over GF(4). Distinct queries have
    # stacked rank four. The changed set of queries below is constant.
    # Then different honest queries form conflict edges for B=2.
    F = [tuple(x ^ mul(r, y) for x, y in product(F4, repeat=2)) for r in F4]

    def pairrank(M, N):
        return clog(len(set(zip(M, N))))

    check(all(pairrank(F[r], F[t]) == (2 if r == t else 4) for r, t in product(F4, repeat=2)))

    def graph(P, Q, B):
        rows = list(product(F4, repeat=2))
        return tuple(
            tuple(
                (r, u) != (t, v) and (r == t or pairrank(P[r], P[t]) - pairrank(Q[u], Q[v]) >= B)
                for t, v in rows
            )
            for r, u in rows
        )

    constant = [F[0]] * 4
    edge = graph(F, constant, 2)
    H = scale(0, identity(16))
    check(psd(H) and all(H[i][i] <= 0 for i in range(16)))
    check(all(edge[i][j] or H[i][j] == -1 for i, j in product(range(16), repeat=2) if i != j))
    # Any invertible change of input coordinates preserves all pair ranks.
    Fp = [tuple(mul(2, x) ^ mul(r, y ^ x) for x, y in product(F4, repeat=2)) for r in F4]
    edge = graph(F, Fp, 1)
    check(all(not edge[5 * i][5 * j] for i, j in product(F4, repeat=2)))
    for K in (1, 2, 3):
        check(4 * (K - 1) - 4 * 3 < 0)
    # Check sum_{a,b} P_b P_a^2 P_b <= I for two incompatible
    # sub-POVMs. The order of the factors matters.
    P = ((1, 0), (0, 0))
    R = scale(Q(1, 25), ((9, 12), (12, 16)))
    check(mm(P, R) != mm(R, P))
    for p, q in product((Q(1, 3), Q(1)), repeat=2):
        A = (P, scale(p, sub(I, P)))
        B = (R, scale(q, sub(I, R)))
        S = add(*(mm(mm(y, mm(x, x)), y) for x, y in product(A, B)))
        check(psd(S) and psd(sub(I, S)))
    # The parameter arithmetic is conditional. No existence test
    # for matrices indexed by exponentially many advice strings.
    print("Conditional two-query criterion only. A  C0  u  log2(J/u)  p-offset  b-offset")
    for A, C0 in product((8, 16, 1024), (4, 32, 1024)):
        G = (A + C0) ** 2
        c0 = 12 + 3 * clog(C0)
        v = clog(A + C0)
        u = 1056 + clog(G**4) + 100 + c0
        J = u << (342 + c0)
        check(u <= 1200 + 12 * v and J <= u << (356 + 3 * v))
        shifts = []
        for logL in (1023, 2047, 4095):
            L = 1 << logL
            q = L - 1024 - clog(G**3)
            R = q - 3
            m = R - 10 * J - 40 * u
            d = m - 14
            s = d - 48
            p = s - 12
            steps = q + 3 - s + int(G & (G - 1) != 0)
            check(steps <= 10 * J + 40 * u + 80)
            check(A * (256 * steps + 16) < (1 << 1020) * G**3)
            M = L - R
            D = M + J + 1 + J * clog(C0 + 1) + 2 * (402 + 40 * u + 2 * J) + R - m
            alpha = 1054 + clog(G**4)
            bmin = min(m - alpha - 12, L - alpha - 6 - D)
            check(bmin > 2 * logL and p > 2 * logL)
            check(max(m + 1, L - alpha + 1 - 6, M + R - alpha + 1 + 3, R) <= q - 2)
            check(s + 16 < d - 20 and s + 18 < L)
            shifts.append((L - p, L - bmin))
        check(len(set(shifts)) == 1)
        if C0 == 4:
            print(A, C0, u, 342 + c0, *map(offset_units, shifts[0]))
    # (C) with log N=256s, log K=224s, B=4096s. If p0>2^-31s
    # then both terms divided by p0^2 add to strictly less than one.
    check(224 - 256 + 31 <= -1 and 224 + 2 * 256 - 4096 // 2 + 62 < -1)
    check(31 - Q(32, 4096) - 2 >= 28)


def plane_obstruction():
    # Direct check of all three-by-three eigenvalue products.
    for q in (2, 4, 8, 16, 32, 64, 128):
        for l in range(1, q + 1):
            d = l * (q - 1)
            e = q * q - 1 - d
            eigen = ((d, e), (q - l, -1 - q + l), (-l, l - 1))
            for (a, b), (c, f) in product(eigen, repeat=2):
                z = 1 + Q(a * c, d) + Q(b * f, e)
                check(z > 0 if (a, b) == (c, f) else z == 0)

    # Different four-slope lists in the plane of order four.
    def typ(g, r, t):
        if r == t:
            return 0
        x, y = r[0] ^ t[0], r[1] ^ t[1]
        return 1 if 0 in (x, y, x ^ y, x ^ mul(g, y)) else 2

    P = tuple(product(F4, repeat=2))
    check(any(typ(2, r, t) != typ(3, r, t) for r, t in product(P, repeat=2)))
    size = (1, 12, 3)
    for r, u in product(P, repeat=2):
        counts = [0, 0, 0]
        for t, v in product(P, repeat=2):
            k = typ(2, r, t)
            if k == typ(3, u, v):
                check(not (r == t and u != v))
                counts[k] += 1
        check(counts == [d * d for d in size])
        check(sum(Q(z, d) for z, d in zip(counts, size)) == len(P))


def parity(x):
    return bin(x).count("1") & 1


def sign(bit):
    return 1 - 2 * bit


@lru_cache(None)
def field(b):
    # Coordinate e_1 + 2 e_2 + ... indexes the tower monomial
    # z_1**e_1 z_2**e_2 ... .  Theta occupies the last coordinate.
    if b == 1:
        return ((0, 0), (0, 1))
    check(b in (2, 4, 8))
    small = field(b // 2)
    n = len(small)

    def multiply(x, y):
        a, b1 = x % n, x // n
        c, d = y % n, y // n
        t = small[b1][d]
        return (small[a][c] ^ small[n // 2][t]) | ((small[a][d] ^ small[b1][c] ^ t) * n)

    return tuple(tuple(multiply(x, y) for y in range(n * n)) for x in range(n * n))


def words(w, b, bits):
    return [(w >> i) & ((1 << b) - 1) for i in range(0, bits, b)]


def evaluate(m, coeff, x):
    ans = 0
    for c in reversed(coeff):
        ans = m[ans][x] ^ c
    return ans


def extract(m, coeff, s, multiplier, output):
    return m[evaluate(m, coeff, s)][multiplier] & ((1 << output) - 1)


def check_psd_integer(a):
    # Fraction-free Schur complements with row-common gcd cancellation.
    n = len(a)
    check(all(a[i][j] == a[j][i] for i in range(n) for j in range(i)))
    for k in range(n):
        p = a[k][k]
        check(p >= 0, "negative Schur pivot")
        if not p:
            check(not any(a[k][k:]))
            continue
        divisor = 0
        for i in range(k + 1, n):
            for j in range(i, n):
                z = p * a[i][j] - a[i][k] * a[k][j]
                divisor = gcd(divisor, z)
                a[i][j] = a[j][i] = z
        if divisor > 1:
            for i in range(k + 1, n):
                for j in range(k + 1, n):
                    a[i][j] //= divisor


# Miniature with two fixed sibling parity forms. Width m=2, ell=1, b=1 and two indices.
# Bit order in a base ciphertext is R, W, tag, starting at the low end.
# Map the 11-bit base key into two 6-bit children using a zero pad.
@lru_cache(None)
def base_enc(w, msg, R):
    m = field(2)
    a = w & 1
    u, v, j, h, c = words(w >> 1, 2, 10)
    W = msg ^ a ^ (m[u][R] & 1)
    tag = c ^ m[h][R ^ m[j][W]]
    return R | W << 2 | tag << 3


@lru_cache(None)
def seed_pair(w, shift):
    A, B, A1, B1 = words(shift, 1, 4)
    return tuple(
        (
            parity(w & mask) ^ (A & (B if i else 1)),
            parity((w >> 6) & mask) ^ (A1 & (B1 if i else 1)),
        )
        for i, mask in enumerate((3, 5))
    )


@lru_cache(None)
def tag_vector(x, z):
    return sum(extract(field(1), words(x, 1, 5), a, u, 1) << i for i, (a, u) in enumerate(z))


def enc(key, msg, R):
    w, shift, pad = key
    x = base_enc(w, msg, R)
    return x | ((pad ^ tag_vector(x, seed_pair(w, shift))) << 5)


def mul_f4(x, y):
    # In the order 1,z,1+z, multiplication adds exponents modulo three.
    return 1 + (x + y - 2) % 3 if x and y else 0


@lru_cache(None)
def decode_base(w, x):
    pad = w & 1
    u, j, h, c = ((w >> shift) & 3 for shift in (1, 5, 7, 9))
    nonce, masked, tag = x & 3, (x >> 2) & 1, x >> 3
    if tag != c ^ mul_f4(h, nonce ^ (j if masked else 0)):
        return 2
    return masked ^ pad ^ (mul_f4(u, nonce) & 1)


@lru_cache(None)
def decode_tags(w, shift, x):
    # Use the explicit two sibling parity forms and the two evaluations
    # over F_2. This does not call the encoder's seed or hash routines.
    bits = [(w >> i) & 1 for i in range(12)]
    a, b, c, d = ((shift >> i) & 1 for i in range(4))
    result = 0
    for i in (0, 1):
        point = bits[0] ^ bits[1 + i] ^ (a if i == 0 else a * b)
        multiplier = bits[6] ^ bits[7 + i] ^ (c if i == 0 else c * d)
        value = parity(x) if point else x & 1
        result |= (multiplier * value) << i
    return result


def dec(key, C):
    w, shift, pad = key
    x = C & 31
    msg = decode_base(w, x)
    if msg == 2 or (C >> 5) != pad ^ decode_tags(w, shift, x):
        return 2
    return msg


def joint_rows():
    for w, shift in product(range(2048), range(16)):
        key = (w, shift, 0)
        for msg in range(2):
            yield key, msg, [enc(key, msg, r) for r in range(4)]


def code_and_gram():
    # The pad translates both tags by the same amount. Retain all
    # columns in the mixed Gram calculation, with multiplicities.
    grams = [[[0] * 128 for _ in range(128)] for _ in range(2)]
    count = 0
    for k, msg, row in joint_rows():
        check(len(set(row)) == 4)
        for c in range(4):
            actual = (k[0], k[1], c)
            translated = [x ^ (c << 5) for x in row]
            for r, x in enumerate(translated):
                check(enc(actual, msg, r) == x and dec(actual, x) == msg)
                for y in translated:
                    grams[msg][x][y] += 1
                count += 1
    # Start at the decoder for every key and every possible ciphertext.
    keys_checked = inverse = 0
    for key in product(range(2048), range(16), range(4)):
        fibers = [[], [], []]
        for c in range(128):
            fibers[dec(key, c)].append(c)
        keys_checked += 1
        inverse += sum(map(len, fibers))
        check(len(fibers[2]) == 120)
        for msg in (0, 1):
            check(fibers[msg] == sorted(enc(key, msg, r) for r in range(4)))
    check(keys_checked == 1 << 17 and inverse == 1 << 24)
    # T*T has rows normalized by 2^14. Diagonalize only the pad
    # characters. Check each centered block exactly by PSD elimination.
    spectra = []
    for G in grams:
        norm = 1 << 14
        check(all(row[i] * 4 == sum(row) == norm for i, row in enumerate(G)))
        for i, j in product(range(128), repeat=2):
            check(G[i][j] == G[j][i] == G[i & 31][j ^ (i & 96)])
        for a in range(4):
            block = [
                [
                    sum(sign(parity(a & h)) * G[i][j + 32 * h] for h in range(4))
                    - (0 if a else norm // 32)
                    for j in range(32)
                ]
                for i in range(32)
            ]
            check_psd_integer([row[:] for row in block])
            # Absolute row-sum bound, capped by the Markov norm.
            bound = min(norm, max(sum(map(abs, row)) for row in block))
            check_psd_integer(
                [[bound * int(i == j) - block[i][j] for j in range(32)] for i in range(32)]
            )
            spectra.append(str(Q(bound, norm)))
    check(count == 1 << 20)
    check(spectra == ["37/64", "73/128", "5/8", "299/512"] * 2)
    check(max(map(Q, spectra)) ** 3 < Q(1, 4))
    # Genuine conditional success events. Use that the independent
    # tag pads and four shift bits leave the base posterior uniform.
    worst = [0, 0]
    for msg, x in product(range(2), range(32)):
        keys = [w for w in range(2048) if base_enc(w, msg, x & 3) == x]
        check(len(keys) == 256)
        check(len({tuple(words(w >> 1, 2, 8)) for w in keys}) == 256)
        honest = Counter(
            y
            for w in keys
            for r in range(4)
            for a in range(2)
            for y in [base_enc(w, a, r)]
            if y != x
        )
        worst[msg] = max(worst[msg], max(honest.values()))
    check(worst == [112, 112])
    return dict(
        encryptions=count,
        decoder_pairs=inverse,
        gram_blocks=spectra,
        posterior=str(Q(worst[0], 256)),
    )


def main():
    tests = (
        uniform_lengths,
        bounded_lengths,
        resource_margin,
        count_ledger,
        labels,
        fibers,
        fourth_order,
        ratio_test,
        walk_count,
        ordered_products,
        finite_game,
        kernel_test,
        dyadic_profiles,
        cutoff_identities,
        hardy,
        hash_geometry,
        rotated_merge,
        cutoff_chain,
        petz,
        signed_overlap,
        grouping,
        rotations,
        spectral_bins,
        moments,
        merger,
        coherent_hash,
        prefix_pruning,
        normalized_marginal,
        operator_witnesses,
        two_query,
        plane_obstruction,
        code_and_gram,
    )
    for test in tests:
        detail = test()
        print(test.__name__, "OK", *([detail] if detail is not None else []))
    check(len(tests) == len(set(tests)) == 32)
    print(len(tests), "finite groups passed.")
    print("The uniform bound allows arbitrary shared states. The linear exponent")
    print("uses the stated resource bound. The unrestricted linear exponent is open.")


if __name__ == "__main__":
    main()
