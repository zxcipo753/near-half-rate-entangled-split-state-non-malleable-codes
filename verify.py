"""Finite checks for near-half-rate entangled split-state coding (Python 3.9+).

All examples use exact integers or rational numbers. The reduced parameters
test identities, enumeration and protocol order. They do not instantiate
the asymptotic code or certify security against arbitrary strategies.
"""

import json
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, product
from math import gcd


def check(condition, label="failed invariant"):
    if not condition:
        raise ArithmeticError(label)


def parity(x):
    return bin(x).count("1") & 1


def sign(bit):
    return 1 - 2 * bit


def xor_sum(seq):
    ans = 0
    for x in seq:
        ans ^= x
    return ans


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


@lru_cache(None)
def trace_bit(b, x):
    m = field(b)
    ans = 0
    for _ in range(b):
        ans ^= x
        x = m[x][x]
    check(ans < 2)
    return ans


def words(w, b, bits):
    return [(w >> i) & ((1 << b) - 1) for i in range(0, bits, b)]


def evaluate(m, coeff, x):
    ans = 0
    for c in reversed(coeff):
        ans = m[ans][x] ^ c
    return ans


def extract(m, coeff, s, multiplier, output):
    return m[evaluate(m, coeff, s)][multiplier] & ((1 << output) - 1)


def fields_and_lists():
    products = 0
    for b in (1, 2, 4, 8):
        m = field(b)
        q = 1 << b
        check(trace_bit(b, q // 2) == 1)
        for x in range(q):
            check(m[x][x] ^ x != q // 2)
            check(sorted(m[x]) == (list(range(q)) if x else [0] * q))
            for y in range(q):
                check(m[x][y] == m[y][x])
                check(trace_bit(b, x ^ y) == trace_bit(b, x) ^ trace_bit(b, y))
                for j in range(b):
                    z = 1 << j
                    check(m[x][y ^ z] == m[x][y] ^ m[x][z])
                    check(m[x][m[y][z]] == m[m[x][y]][z])
                products += 1
    # The common one-bit list, with reduced field sizes and exact sign sums.
    m, sub = field(4), field(2)
    cases = 0
    for w in range(1, 256):
        P = words(w, 4, 8)
        dots = 0
        zeroes = 0
        for a in range(16):
            z = evaluate(m, P, a)
            for b in range(4):
                v = evaluate(sub, words(z, 2, 4), b)
                zeroes += int(not v)
                dots += sum(sign(trace_bit(2, u)) for u in sub[v])
        check(dots == 4 * zeroes and zeroes <= 4 + 16)
        cases += 1
    # Weak design, including within-grid and between-grid overlaps.
    q = 16
    grids = 0
    previous = []
    remain = 257
    while remain:
        size = (remain + 3) // 4
        for index in range(size):
            coeff = words(index, 4, 12)
            row = {(grids, a, evaluate(m, coeff, a)) for a in range(q)}
            check(sum(1 << len(row & other) for other in previous) < 257)
            previous.append(row)
        grids += 1
        remain -= size
    check((products, cases, grids, len(previous)) == (65812, 255, 17, 257))
    return dict(products=products, list_differences=cases, design_grids=grids)


# Exact symmetric matrices on a two-dimensional real Hilbert space.
I = (1, 0, 0, 1)
O = (0, 0, 0, 0)
X = (0, 1, 1, 0)
Z = (1, 0, 0, -1)


def add(*args):
    return tuple(map(sum, zip(*args))) if args else O


def times(t, a):
    return tuple(t * x for x in a)


def sub(a, b):
    return add(a, times(-1, b))


def mul(a, b):
    w, x, y, z = a
    d, e, f, g = b
    return (w * d + x * f, w * e + x * g, y * d + z * f, y * e + z * g)


def adj(a):
    return (a[0], a[2], a[1], a[3])


def sq(a):
    return mul(adj(a), a)


def sandwich(a, b):
    return mul(adj(a), mul(b, a))


def inv(a):
    det = a[0] * a[3] - a[1] * a[2]
    check(det)
    return times(Q(1) / det, (a[3], -a[1], -a[2], a[0]))


def tr(a):
    return a[0] + a[3]


def psd(a):
    return a[1] == a[2] and min(a[0], a[3]) >= 0 and a[0] * a[3] >= a[1] * a[2]


def projector(a, bit=0):
    return times(Q(1, 2), add(I, times(sign(bit), a)))


def bell(a, b):
    return Q(1, 2) * tr(mul(adj(a), b))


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


def entropy_projection():
    # Four cq blocks, two eigenvalues each, opposite off-diagonal entries.
    # The marginal and the individual matrices have different eigenbases.
    rows = []
    for j in range(4):
        P = (Q(9, 25), Q(12 * sign(j & 1), 25), Q(12 * sign(j & 1), 25), Q(16, 25))
        if j >= 2:
            P = projector(Z, j & 1)
        check(sq(P) == P and tr(P) == 1)
        rows.append([(Q(7, 32), P), (Q(1, 32), sub(I, P))])
    A = [add(*(times(p, U) for p, U in row)) for row in rows]
    R = add(*A)
    check(R[1] == 0 and R[0] != R[3] and tr(R) == 1)
    check(mul(A[0], R) != mul(R, A[0]))
    tail, lost, moment = Q(), Q(), Q()
    retained = []
    # Dyadic deletion with threshold 2^2.
    for row in rows:
        new = O
        for p, U in row:
            h = 0
            while (1 << (h + 1)) * p <= 1:
                h += 1
            check(Q(1, 2 << h) < p <= Q(1, 1 << h))
            keep = O
            for j in (0, 1):
                T = projector(Z, j)
                f = R[3 * j]
                prob = p * tr(mul(U, T))
                moment += prob * f / p
                tail += prob * int(f < 4 * p)
                if f >= Q(4, 2 << h):
                    keep = add(keep, T)
                else:
                    lost += prob
            new = add(new, times(p, sandwich(keep, U)))
        check(psd(new) and psd(sub(R, new)))
        retained.append(new)
    check((moment, lost, tail) == (4, Q(301, 800), Q(7, 8)))
    check(1 - tr(add(*retained)) == lost <= tail)
    # Noncommuting CQ smoothing and exact cutoff in the tree descent.
    heavy = [row[0][1] for row in rows]
    compressed = [sandwich(p, a) for p, a in zip(heavy, A)]
    check(psd(sub(R, add(*compressed))))
    check(tr(add(*compressed)) == Q(7, 8))
    check(sum(tr(mul(p, add(*compressed))) for p in heavy) <= 4 * max(R[0], R[3]))
    return dict(spectral_tail=str(tail), deleted=str(lost), exp_moment=str(moment))


def small_tree():
    # Two levels of binary branching, two-bit leaves. All nonzero
    # common linear forms on the children. Count all 2-point inputs.
    def indices(x):
        a = [x & 15, x >> 4]
        return tuple(tuple(parity(y & mask) for y in a) for mask in range(1, 16)) + tuple(
            (parity((w & 3) & mask), parity((w >> 2) & mask))
            for w in a
            for mask in range(1, 4)
        )

    h = [indices(x) for x in range(256)]
    hist = Counter()
    for i in range(256):
        for j in range(i):
            different = sum(x != y for x, y in zip(h[i], h[j]))
            check(different >= 10)
            hist[different] += 1
    # All linear two-planes through zero. For a translate of any one
    # of them the image sizes agree, by linearity of every row.
    planes = {tuple(sorted((a, b, a ^ b))) for a in range(1, 256) for b in range(1, a)}
    perfect = 0
    for plane in planes:
        full = max(len({h[z][idx] for z in (0,) + plane}) for idx in range(len(h[0])))
        check(full in (2, 4))
        perfect += int(full == 4)
    check(sum(hist.values()) == 32640)
    check(len(planes) == 10795 and perfect == 10786)
    # A two-shell entropy upper bound, expressed in bits without logs
    # by choosing power-of-two ranks and using one bit for the flag.
    for p in (Q(), Q(1, 37), Q(1, 2), Q(1)):
        log_dim, width, loss = 5, 16, Q(1, 8)
        high = log_dim + (1 - loss) * width
        full = log_dim + width
        bound = 1 + (1 - p) * high + p * full
        check(bound == 1 + high + p * loss * width <= 1 + high + p * width)
    return dict(pairs=sum(hist.values()), planes=len(planes), full_row=perfect)


def hash_and_coherence():
    # Sum of the four projectors is 2I. The sum in each selected
    # hash cell can fail to commute with the desired projector.
    projectors = [projector(Z), projector(X), projector(Z, 1), projector(X, 1)]
    check(add(*projectors) == times(2, I))
    tau = Q(1, 8)
    pairs = 0
    noncommuting = 0
    for J, pj in enumerate(projectors):
        error, collisions = O, O
        for a, b in product(range(16), repeat=2):
            g = [0, a, b, a ^ b]
            S = add(*(p for i, p in enumerate(projectors) if g[i] == g[J]))
            noncommuting += int(mul(S, pj) != mul(pj, S))
            collisions = add(collisions, sub(S, pj))
            reg = add(S, times(tau, I))
            M = mul(S, inv(reg))
            check(psd(M) and psd(sub(I, M)) and psd(sub(M, times(1 / (1 + tau), pj))))
            check(add(M, times(tau, inv(reg))) == I)
            # Squared error of the inverse-square-root instrument on
            # the range of pj by a rational lower bound on the overlap.
            deficit = tau + tr(mul(pj, sub(S, pj)))
            check(1 / (1 + deficit) >= (max(0, 1 - deficit / 2)) ** 2)
            error = add(error, sq(sub(M, pj)))
            pairs += 1
        check(times(Q(1, 256), collisions) == times(Q(1, 16), sub(times(2, I), pj)))
        mean = times(Q(1, 256), error)
        slack = sub(times(Q(1, 8), I), mean)
        check(psd(slack) and slack[0] * slack[3] > slack[1] ** 2)
        if J == 0:
            check(mean == (Q(80344, 6245001), 0, 0, Q(4263799, 37470006)))
    check((pairs, noncommuting) == (1024, 120))
    # Evaluate F_l itself at a collision with rational square roots.
    # The two rank-one ranges have overlap 3/5. Eigenvalues of S
    # are 8/5 and 2/5. Adding 9/100 gives (13/10)^2 and (7/10)^2.
    pair = [projector(Z), (Q(9, 25), Q(12, 25), Q(12, 25), Q(16, 25))]
    S = add(*pair)
    high = times(Q(5, 6), sub(S, times(Q(2, 5), I)))
    check(sq(high) == high and tr(high) == 1)
    reg = add(S, times(Q(9, 100), I))
    root = add(times(Q(13, 10), high), times(Q(7, 10), sub(I, high)))
    check(psd(root) and sq(root) == reg)
    F = [mul(p, inv(root)) for p in pair]
    M = add(*map(sq, F))
    check(M == mul(S, inv(reg)) and psd(sub(I, M)))
    check(sq(F[0]) != mul(F[0], adj(F[0])))
    for j in range(2):
        e = pair[j]
        direct = add(*(sq(sub(v, e if j == l else O)) for l, v in enumerate(F)))
        overlap = tr(mul(e, F[j]))
        check(tr(mul(direct, e)) == 1 + tr(mul(e, M)) - 2 * overlap)
        check(overlap**2 * tr(mul(e, reg)) >= 1)
        check(tr(mul(direct, e)) <= Q(9, 100) + tr(mul(e, pair[1 - j])))
    # Identity (24) and the cross term resulting from a later effect.
    orders = coherent = 0
    for pj, q1, q2, T in permutations(projectors):
        pieces = [pj, mul(q1, sub(I, pj)), mul(sub(I, q1), sub(I, pj))]
        pieces = pieces[:2] + [mul(q2, pieces[2]), mul(sub(I, q2), pieces[2])]
        check(add(*pieces) == I and add(*(sq(v) for v in pieces)) == I)
        all_terms = add(*(mul(adj(v), mul(T, u)) for v in pieces for u in pieces))
        check(all_terms == T)
        coherent += int(add(*(sandwich(v, T) for v in pieces)) != T)
        orders += 1
    check(orders == coherent == 24)

    # Two orthogonal bands and a common label. Interchange the two
    # projectors in the second band. Apply the instrument without reading
    # a band label, then compare squared errors with the two separate sums.
    for j in (0, 1):
        maps = [F, F[::-1]]
        desired = [pair[j], pair[1 - j]]
        blocks = [(2, -3), (-4, 1)]
        total = Q()
        for label in range(2):
            stacked = []
            for band, (x, y) in enumerate(blocks):
                op = maps[band][label]
                a, b, c, d = sub(op, desired[band] if j == label else O)
                stacked.extend((a * x + b * y, c * x + d * y))
            total += sum(t * t for t in stacked)
        separate = Q()
        for ops, pj, (x, y) in zip(maps, desired, blocks):
            diag = add(M, pj, times(-1, mul(pj, ops[j])), times(-1, mul(adj(ops[j]), pj)))
            separate += x * x * diag[0] + x * y * (diag[1] + diag[2]) + y * y * diag[3]
        check(total == separate and total > 0)

    # The eigenvalues of A+B are q and q*2**(-gap). Evaluate the
    # coherent and pinched effects independently, including a sign change.
    for gap in (2, 10, 24, 48, 192):
        u = Q(1, 1 << (gap // 2))
        q = 1 / (1 + u * u)
        A = times(q / 2, (1, u, u, u * u))
        B = times(q / 2, (1, -u, -u, u * u))
        check(psd(A) and psd(B) and add(A, B) == (q, 0, 0, q * u * u))
        top, bottom = projector(Z), projector(Z, 1)
        effect = projector(X)
        for block, expected in ((A, 1), (B, -1)):
            mixed = mul(top, mul(block, bottom))
            diagonal = add(sandwich(top, block), sandwich(bottom, block))
            coherent_prob = tr(mul(effect, block))
            pinched_prob = tr(mul(effect, diagonal))
            check(coherent_prob == q * (1 + expected * u) ** 2 / 4)
            check(
                coherent_prob - pinched_prob
                == 2 * tr(mul(effect, mixed))
                == expected * q * u / 2
            )
            check(tr(sq(mixed)) == (q * u / 2) ** 2)
            check(tr(sq(mixed)) <= (2 * tr(mul(top, add(A, B))) * u) ** 2)
    return dict(
        hash_cases=pairs,
        noncommuting=noncommuting,
        telescopings=orders,
        interference=coherent,
    )


def peeling_check():
    # A cq ensemble with two successive seed bins. First group by
    # position 0, then position 1. Each first bin is diagonal in Z.
    # The second bin includes off-diagonal mass from the other group.
    p, q = projector(Z), projector(Z, 1)
    v = (Q(9, 25), Q(12, 25), Q(12, 25), Q(16, 25))
    raw = [add(times(4, p), q), q, times(4, v), times(4, sub(I, v))]
    check(all(psd(e) for e in raw))
    seed = [[0, 0, 1, 1], [0, 1, 0, 1]]
    # At cutoff 2 the second step sees 4p+4v and 4(I-v).
    rows = raw[:]
    retained = [I] * 4
    gone = [O] * 4
    totals = [tr(add(*rows))]
    for step in range(2):
        old = add(*rows)
        for z in range(2):
            js = [j for j in range(4) if seed[step][j] == z]
            group = add(*(rows[j] for j in js))
            if step == 0:
                light = q if z == 0 else O
            elif z == 0:
                light = times(Q(5, 24), sub(times(Q(32, 5), I), group))
            else:
                light = v
            check(psd(light) and sq(light) == light)
            check(mul(group, light) == mul(light, group))
            rest = sub(I, light)
            check(psd(sub(times(2, light), sandwich(light, group))))
            check(psd(sub(sandwich(rest, group), times(3, rest))))
            for j in js:
                gone[j] = add(gone[j], mul(light, retained[j]))
                retained[j] = mul(rest, retained[j])
                rows[j] = sandwich(rest, rows[j])
                check(rows[j] == sandwich(adj(retained[j]), raw[j]))
                check(psd(sub(times(4, I), rows[j])))
        check(psd(sub(old, add(*rows))))
        totals.append(tr(add(*rows)))
    check(totals == [14, 12, Q(52, 5)])
    check(mul(retained[0], p) != mul(p, retained[0]))
    check(all(add(x, y) == I for x, y in zip(retained, gone)))
    return list(map(str, totals))


def quantum_tag():
    # m=8, one-bit tag and 256 base words. The caps are 1/256
    # on the right and 2/256 times the uniform state on the left.
    M = field(4)
    effects, source = [], []
    for v in range(256):
        effects.append(
            [times(Q(1, 256), projector(X if v & 1 else Z, t)) for t in range(2)]
        )
        source.append([times(Q(1, 512), projector(Z if v & 2 else X, c)) for c in range(2)])
    check(add(*(e for row in effects for e in row)) == I)
    check(add(*(a for row in source for a in row)) == times(Q(1, 2), I))
    for v in range(256):
        check(add(*effects[v]) == times(Q(1, 256), I))
        check(add(*source[v]) == times(Q(1, 512), I))
    # Rotate the X basis to Y on both sides of the trace pairing.
    # On a Bell vector use the conjugate basis in the first lab. Compute
    # the amplitudes with Gaussian integers, independently of the trace
    # calculation. Omitting the conjugation fails in the Y/Y settings.
    def ray(axis, bit):
        if axis == "Z":
            return ((1 - bit, 0), (bit, 0)), 1
        return ((1, 0), (0, sign(bit))), 2

    def bell_probability(first, second, conjugate=True):
        a, na = first
        b, nb = second
        real = imag = 0
        for (u, v), (x, y) in zip(a, b):
            if conjugate:
                v = -v
            real += u * x - v * y
            imag += u * y + v * x
        return Q(real**2 + imag**2, 2 * na * nb)

    prob = steered = wrong = pairs = 0
    dist = Counter()
    cache = {}
    for v, z in product(range(256), repeat=2):
        e = extract(M, (v & 15, v >> 4), z & 15, z >> 4, 1)
        dist[v] += int(e == 0)
        key = v & 1, z & 2, e
        if key not in cache:
            direct = sum(tr(mul(source[z][c], effects[v][e ^ c])) for c in range(2))
            rays = [
                (ray("Z" if z & 2 else "Y", c), ray("Y" if v & 1 else "Z", e ^ c))
                for c in range(2)
            ]
            good = sum(bell_probability(a, b) for a, b in rays) / 256**2
            bad = sum(bell_probability(a, b, False) for a, b in rays) / 256**2
            check(direct == good)
            check(all((v0 * (1 << 18)).denominator == 1 for v0 in (direct, good, bad)))
            cache[key] = tuple(int(v0 * (1 << 18)) for v0 in (direct, good, bad))
        a, b, c = cache[key]
        prob += a
        steered += b
        wrong += c
        pairs += 1
    check(pairs == 65536)
    check(prob == steered and wrong != prob)
    check(max(dist[v] for v in range(1, 256)) == 136)
    # Nontrivial unscaled bound from (2) with deficit zero.
    p = Q(prob, 1 << 18)
    check(p == Q(527, 1024))
    check((p - Q(1, 2)) ** 2 <= Q(1, 2) * (Q(1, 128) + Q(1, 16)) < Q(1, 4))
    return dict(seed_base_pairs=pairs, success=str(p))


# Miniature of (8)-(9). Width m=2, ell=1, b=1 and two indices.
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
    return sum(
        extract(field(1), words(x, 1, 5), a, u, 1) << i for i, (a, u) in enumerate(z)
    )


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


def shifts():
    # An independent test over F_16 of the character calculation for
    # (9). Even repeated unshifted seeds must permit cancellation.
    M = field(4)
    total = 0
    peak = Q()
    for diff in ((1, 2), (0, 1, 1), (3, 0, 1), (1, 0, 0, 1)):
        coeff = [evaluate(M, diff, j) for j in range(16)]
        for left, right in [((5, 5, 5), (8, 8, 8)), ((0, 3, 7), (2, 6, 11))]:
            agg = [0] * 8
            for A, B in product(range(16), repeat=2):
                pts = (1, B, M[B][B])
                val = [coeff[l ^ M[A][b]] for l, b in zip(left, pts)]
                for mask in range(1, 8):
                    factors = [v * int(mask >> i & 1) for i, v in enumerate(val)]
                    phase = xor_sum(M[x][y] for x, y in zip(right, factors))
                    scalar = sign(trace_bit(4, phase))
                    roots = sum(evaluate(M, factors, t) == 0 for t in range(16))
                    if any(factors):
                        check(roots <= 2)
                    agg[mask] += scalar * roots
                    if A in (0, 1, 3):
                        raw = sum(
                            sign(trace_bit(4, phase ^ M[a1][evaluate(M, factors, b1)]))
                            for a1, b1 in product(range(16), repeat=2)
                        )
                        check(
                            raw == scalar * 16 * roots,
                            "field phase survives the multiplier sum",
                        )
            for mask in range(1, 8):
                v = Q(abs(agg[mask]), 16**3)
                check(v <= Q(1 + len(diff) - 1 + 2, 16))
                peak = max(peak, v)
                total += 1
    check(total == 56 and peak == Q(991, 4096))
    # Two equal evaluation rows have constant parity after independent
    # fixed masks. Moving the second point changes this distribution.
    controls = []
    for z2 in (5, 6):
        trials = Counter()
        for x in range(256):
            coeff = words(x, 4, 8)
            t0 = 1 ^ extract(M, coeff, 5, 8, 1)
            t1 = extract(M, coeff, z2, 8, 1)
            trials[t0 ^ t1] += 1
        controls.append(trials)
    check(controls == [{1: 256}, {0: 128, 1: 128}])
    return dict(shifted_characters=total, largest_absolute=str(peak))


def split_povm():
    # One common instrument on a qubit followed by a 4-base, 2-tag
    # continuation. Both the first measurement and later effects vary.
    roots = [(Q(3, 5), 0, 0, Q(4, 5)), (Q(4, 5), 0, 0, Q(3, 5))]
    check(add(*(sq(j) for j in roots)) == I)
    axes = [Z, times(-1, Z), X, times(-1, X)]
    highs = [projector(a) for a in axes]
    lows = [sub(I, p) for p in highs]
    means = [add(times(Q(3, 8), p), times(Q(1, 8), q)) for p, q in zip(highs, lows)]
    check(add(*means) == I and add(*highs) == times(2, I))
    B = {}
    raw = {}
    for c, y, i, t in product(range(8), range(2), range(4), range(2)):
        flip = sign(parity((i + 1) & c) ^ y ^ t)
        V = X if i < 2 else Z
        T = add(times(Q(1, 2), means[i]), times(Q(flip, 32), V))
        tweak = times(Q(sign((c & 1) ^ t), 128), X)
        # A further opposing term changes the first outcome marginal
        # between settings, while its mean stays fixed.
        B[c, y, i, t] = add(
            sandwich(roots[y], T), times(Q(sign(y ^ parity(5 & c)), 256), Z), tweak
        )
        check(psd(B[c, y, i, t]))
        raw[c, y, i, t] = times(Q(1, 8), sandwich(inv(roots[y]), B[c, y, i, t]))
        check(sandwich(roots[y], raw[c, y, i, t]) == times(Q(1, 8), B[c, y, i, t]))
    for c in range(8):
        check(add(*(b for (k, _, _, _), b in B.items() if k == c)) == I)
    signed = 0
    negatives = 0
    tested = 0
    for y in range(2):
        effects = {}
        for i in range(4):
            v = add(*(raw[c, y, i, t] for c, t in product(range(8), range(2))))
            check(v == means[i])
            check(mul(v, highs[i]) == times(Q(3, 8), highs[i]))
            check(mul(v, lows[i]) == times(Q(1, 8), lows[i]))
        for c in range(8):
            c_total = add(*(raw[c, y, i, t] for i, t in product(range(4), range(2))))
            check(psd(sub(times(Q(2, 8), I), c_total)))
            filtered = O
            for i, t in product(range(4), range(2)):
                A, U, P = projector(X if (i + c) % 2 else Z, t), raw[c, y, i, t], highs[i]
                high = sandwich(lows[i], U)
                filtered = add(filtered, high)
                diff = sub(U, high)
                check(diff == sub(add(mul(P, U), mul(U, P)), sandwich(P, U)))
                signed += int(mul(P, U) != mul(U, P))
                # The concentrated difference is genuinely signed.
                negatives += int(not psd(diff))
                check(bell(A, diff) == 2 * bell(A, mul(P, U)) - bell(A, sandwich(P, U)))
                check(psd(sub(times(2, add(U, sandwich(P, U))), high)))
                tested += 1
            check(psd(sub(times(Q(2 * (2 + 8), 8), I), filtered)))
            effects[c] = add(filtered, times(Q(3, 32), I))
        check(add(*effects.values()) == I)
        # The selected total operator, including a dummy. Miniature
        # message fibers are two cyclic neighbors of each key.
        H = [times(4, add(effects[k], effects[(k + 1) % 8])) for k in range(8)]
        check(add(*H) == times(8, I))
        moment = times(Q(1, 8), add(*(sq(sub(h, I)) for h in H)))
        # Centered Markov norm <=1, largest C effect <=2 I/8.
        check(psd(sub(times(2, I), moment)) and tr(moment) > 0)
    # Singular normalization identity, with genuine off-diagonal entries.
    H, root, proj = (4, 0, 0, 0), (2, 0, 0, 0), (1, 0, 0, 0)
    check(sq(root) == H)
    for e in (-1, 1):
        rho = (Q(1, 4), Q(e, 8), Q(e, 8), Q(3, 4))
        check(tr(mul(rho, H)) == 1 and mul(H, rho) != mul(rho, H))
        check(tr(mul(rho, sq(sub(I, root)))) <= 2 * tr(mul(rho, sub(I, proj))))
        for f in (Q(1, 5), Q(4, 5)):
            check(tr(mul(rho, times(f, H))) == tr(mul(sandwich(root, rho), times(f, I))))
    check(tested == signed == negatives == 128)
    return dict(second_effects=tested, noncommuting=signed, indefinite=negatives)


def bell_experiment():
    # All parameters of (8)-(9) are as above. For this outer experiment
    # the derived key is uniform with an independent spare setting bit.
    # On outcome 1 the left player sets J and toggles the spare bit.
    # On outcome 1 the right player sets a particular valid ciphertext.
    A = [Z, X]
    B = [times(Q(1, 5), add(times(3, Z), times(k, X))) for k in (4, -4)]
    chsh = sum(sign(i * j) * bell(A[i], B[j]) for i, j in product(range(2), repeat=2))
    local = max(x * (z + w) + y * (z - w) for x, y, z, w in product((-1, 1), repeat=4))
    check(chsh == Q(14, 5) and local == 2)
    rates = Counter()
    for i, j, a, b in product(range(2), repeat=4):
        l, r = projector(A[i], a), projector(B[j], b)
        check(sq(l) == l and sq(r) == r)
        prob = bell(l, r)
        check(prob == (1 + sign(a ^ b) * bell(A[i], B[j])) / 4)
        check(prob >= 0 and (prob * 20).denominator == 1)
        rates[j, a, b] += int(prob * 20)
    for j in range(2):
        check(sum(rates[j, a, b] for a, b in product(range(2), repeat=2)) == 40)
    J = (19, 5, 3)
    fixed = enc(J, 1, 2)
    law = [0] * 4
    for C, a, b in product(range(128), range(2), range(2)):
        out = fixed if b else C
        sym = dec(J, out) if a else (3 if out == C else 2)
        law[sym] += rates[C & 1, a, b]
    check(fixed == 66 and law == [28, 1692, 1733, 1667])
    check(sum(law) == 128 * 40 and min(law) > 0)
    # Counts of the selected incidences by base input and by decryption
    # of the fixed return. The second computation forces a,c and the pads.
    real = [Counter(), Counter()]
    for w, s in product(range(2048), range(16)):
        for msg in range(2):
            row = [enc((w, s, 0), msg, u) for u in range(4)]
            for mask in range(4):
                changed = dec((w, s, mask), fixed)
                for C in row:
                    real[msg][C ^ (mask << 5), changed] += 1
    M = field(2)
    tvs = []
    for msg in range(2):
        observed = [0] * 3
        total = 0
        for C in range(128):
            R, W, T = C & 3, (C >> 2) & 1, (C >> 3) & 3
            posterior = Counter()
            for u, v, j, h in product(range(4), repeat=4):
                a = W ^ msg ^ (M[u][R] & 1)
                c = T ^ M[h][R ^ M[j][W]]
                w = a | u << 1 | v << 3 | j << 5 | h << 7 | c << 9
                for s in range(16):
                    mask = (C >> 5) ^ tag_vector(C & 31, seed_pair(w, s))
                    posterior[dec((w, s, mask), fixed)] += 1
            check(sum(posterior.values()) == 4096)
            for val in range(3):
                count = real[msg][C, val]
                check(count == posterior[val], "selected vs forced posterior")
                for a, b in product(range(2), repeat=2):
                    out = fixed if b else C
                    sym = dec(J, out) if a else (val if b else msg)
                    observed[sym] += count * rates[C & 1, a, b]
                    total += count * rates[C & 1, a, b]
        ideal = law[:3]
        ideal[msg] += law[3]
        check(total == sum(observed) == 4096 * sum(ideal))
        tv = Q(sum(abs(z - 4096 * y) for z, y in zip(observed, ideal)), 2 * total)
        check(observed == ([7045120, 7045120, 6881280], [229376, 13860864, 6881280])[msg])
        check(tv == Q(53, 5120))
        tvs.append(str(tv))
    check(len(tvs) == 2)
    return dict(chsh=str(chsh), reference=law, errors=tvs)


def inner_controls():
    m = field(2)

    def advice(x, y):
        a, b = x & 3, y & 3
        return a, b, evaluate(m, words(x, 2, 4), a ^ b), evaluate(m, words(y, 2, 4), a ^ b)

    def double(g):
        return [e for z in g for i in range(2) for e in ((z >> i) & 1, 1 - ((z >> i) & 1))]

    def short(w, seed, bits):
        # Toy local routine to check causality, not the large weak design.
        return sum(
            trace_bit(2, m[(seed + j) % 4][evaluate(m, words(w, 2, 8), (seed ^ j) % 4)])
            << j
            for j in range(bits)
        )

    def direct(x, y, g):
        # Separate local calculation using cyclic exponents and
        # Tr(0)=Tr(1)=0, Tr(z)=Tr(z+1)=1 in F_4.
        def local(w, seed, bits):
            result = 0
            for j in range(bits):
                u = (seed ^ j) & 3
                value = 0
                for i in (6, 4, 2, 0):
                    value = mul_f4(value, u) ^ ((w >> i) & 3)
                result |= (mul_f4(value, (seed + j) & 3) >> 1) << j
            return result

        z = local(x, y & 3, 8)
        for bit in g:
            w = local(y, z & 3, 2)
            if bit:
                w = local(y, local(z, w, 2), 2)
            z = local(x, w, 8)
        return local(y, z & 3, 2)

    def primed(y, z, g):
        a = short(y, z & 3, 2)
        return short(y, short(z, a, 2), 2) if g else a

    def honest(y, z, bit, log, at_separation=False):
        log.append("prefix")
        a = short(y, z & 3, 2)
        if bit == 0:
            # Bob holds A privately as W. No A or C message is sent.
            check(not at_separation)
            return a
        if at_separation:
            log.append("primed prefix")
        log.append("A")
        c = short(z, a, 2)
        if at_separation:
            log.append("primed W")
        log.append("C")
        return short(y, c, 2)

    for x, z in permutations(range(16), 2):
        check(sum(advice(x, y)[:3] == advice(z, y)[:3] for y in range(16)) <= 4)
    table = {(x, y): advice(x, y) for x, y in product(range(16), repeat=2)}
    eq = sum(a != b and table[a] == table[b] for a, b in product(table, repeat=2))
    check(eq == 960)
    rounds, positions, zeros = Counter(), Counter(), Counter()
    for i, j in permutations(range(16), 2):
        x, y = i, i ^ 12
        xp, yp = j, j ^ 5
        g, gp = double([i & 3, i >> 2]), double([j & 3, j >> 2])
        sep = next(k for k, pair in enumerate(zip(g, gp)) if pair == (1, 0))
        positions[sep] += 1
        z, zp = short(x, y & 3, 8), short(xp, yp & 3, 8)
        received = None
        for k, (b, bp) in enumerate(zip(g, gp)):
            stage = "before" if k < sep else "at" if k == sep else "after"
            rounds[stage] += 1
            log = []
            if stage == "after":
                check(received == zp)
                wp = primed(yp, received, bp)
                log.append("primed W")
            if stage == "at":
                check(received is None and (b, bp) == (1, 0))
                # Its value uses only the old primed prefix. The log in
                # honest() records when this value is actually sent.
                wp = short(yp, zp & 3, 2)
            old = z
            w = honest(y, z, b, log, stage == "at")
            if stage == "before":
                log.append("old primed Z")
                wp = primed(yp, zp, bp)
                log.append("W")
                z = short(x, w, 8)
                log.append("primed W")
                zp = short(xp, wp, 8)
            else:
                zp = short(xp, wp, 8)
                received = zp
                log.extend(["new primed Z", "W"])
                z = short(x, w, 8)
            if b == 0:
                zeros[stage] += 1
                check(w == short(y, old & 3, 2) and "A" not in log and "C" not in log)
            if stage == "before":
                check(log[-3:] == ["old primed Z", "W", "primed W"])
            elif stage == "at":
                check(
                    log
                    == [
                        "prefix",
                        "primed prefix",
                        "A",
                        "primed W",
                        "C",
                        "new primed Z",
                        "W",
                    ]
                )
            else:
                check(log[0] == "primed W" and log[-2:] == ["new primed Z", "W"])
        check(short(y, z & 3, 2) == direct(x, y, g))
        check(short(yp, received & 3, 2) == direct(xp, yp, gp))
    check(rounds == {"before": 472, "at": 240, "after": 1208})
    check([positions[i] for i in range(8)] == [64, 64, 32, 32, 16, 16, 8, 8])
    check(zeros == {"before": 296, "after": 664})
    # On an unchanged input pair the primed path is absent.
    for (x, y), G in table.items():
        g = double(G)
        z = short(x, y & 3, 8)
        for bit in g:
            log = []
            w = honest(y, z, bit, log)
            check(log == (["prefix", "A", "C"] if bit else ["prefix"]))
            z = short(x, w, 8)
        check(short(y, z & 3, 2) == direct(x, y, g))
    # The input flag does not compare the derived values. Count actual
    # equal values across unequal input pairs in a miniature linear map.
    keys = {}
    for (x, y), G in table.items():
        seed = direct(x, y, double(G))
        keys[x, y] = ((x >> seed) | (x << (4 - seed))) & 15
    coincident = sum(v * (v - 1) for v in Counter(keys.values()).values())
    check(coincident == 4138)
    # All 2 by 3 binary matrices, repair and adaptive seed union bound.
    mats = []
    for a, b in product(range(8), repeat=2):
        row = [parity(a & z) | parity(b & z) << 1 for z in range(8)]
        if len(set(row)) < 4:
            check(sum(abs(row.count(v) - 2) for v in range(4)) >= 8)
            row = [z & 3 for z in range(8)]
        check(set(Counter(row).values()) == {2})
        mats.append(row)
    check(len(mats) == 64)
    for a, b in product(mats, repeat=2):
        for val in range(4):
            check(sum(aa == val or bb == val for aa, bb in zip(a, b)) <= 4)
    return dict(
        colliding_unequal_inputs=eq,
        rounds=rounds,
        zero_rounds=zeros,
        equal_keys_distinct_inputs=coincident,
        linear_maps=len(mats),
    )


def barriers():
    tests = 0
    for n, k in ((1, 1), (2, 1), (2, 2), (2, 3)):
        N, M = 1 << n, 1 << k
        for f in product(range(M), repeat=N):
            cols = Counter(f)
            for pi in permutations(range(N)):
                if any(pi[x] == x for x in range(N)):
                    continue
                row = Counter((f[x], f[pi[x]]) for x in range(N))
                tv = Q(sum(max(0, c * M - cols[b]) for (a, b), c in row.items()), N * M)
                check(1 - Q(N, M * M) <= 2 * tv)
                tests += 1
    check(tests == 39316)
    # Compare a uniform product replacement law with a fixed right
    # choice. Both laws use the base decoder with the same tag triple.
    # Here there are two free pad/mask words of two bits each.
    candidates = [
        (r, w, t)
        for r, w, t in product(range(4), repeat=3)
        if t == field(2)[3][r ^ field(2)[2][w]] ^ 1
    ]

    def read(k, cipher):
        pad, mask = divmod(k, 4)
        r, w, t = cipher
        if t ^ 1 != mul_f4(3, r ^ mul_f4(2, w)):
            return None
        return w ^ pad ^ mul_f4(mask, r)

    joint = Counter()
    for k, r, w in product(range(16), range(4), range(4)):
        cipher = (r, w, 1 ^ mul_f4(3, r ^ mul_f4(2, w)))
        joint[k, cipher] += 1
    check(set(c for _, c in joint) == set(candidates))
    decoded = Counter(read(k, c) for k, c in joint.elements())
    check(decoded == {0: 64, 1: 64, 2: 64, 3: 64})
    misses = Counter()
    for left, right in product(range(16), candidates):
        survivors = Counter(
            read(k, c) for k, c in joint.elements() if k != left and c != right
        )
        check(
            survivors[read(left, right)] == 57
            and sorted(survivors.values()) == [56, 56, 56, 57]
        )
        misses[Q(sum(survivors.values()), sum(joint.values()))] += 1
    check(misses == {Q(225, 256): 256})
    residual = next(iter(misses))
    point = Counter((k, candidates[0]) for k in range(16))
    check(sum(p for (k, c), p in point.items() if c != candidates[0]) == 0)

    # A free diagonal consumes one position per row. In this array
    # the 12 off-diagonal comparisons have constant 3, not 4.
    array = ((0, 2, 3, 1), (1, 3, 2, 0), (2, 0, 1, 3), (3, 1, 0, 2))
    diag = [array[i][i] for i in range(4)]
    check(all(sorted(line) == list(range(4)) for line in [*array, *zip(*array), diag]))
    weights = [[Q(int(k != diag[u]), 3) for k in range(4)] for u in range(4)]
    check(all(sum(row) == 1 for row in zip(*weights)))
    good = 0
    for x, u in product(range(4), repeat=2):
        coordinate = array[x][u]
        dominated = all(int(k == coordinate) <= 3 * weights[u][k] for k in range(4))
        check(dominated == (x != u))
        good += int(dominated)
    check(good == 12)
    # Comparing marginal equations alone cannot simulate a negative copy.
    rows = [[int(i != j) for j in range(3)] for i in range(3)]
    check(all(rows[i][k] == rows[j][k] for i, j, k in permutations(range(3))))
    check(max(rows[j][i] - rows[i][i] for i, j in permutations(range(3), 2)) == 1)
    # Full Gram on the 8 cyclic labels using a small first-level witness.
    s, h, beta = 8, 6, 4
    H = [[(0, 0, 1, -1, 1, -1, 1, -1)[(j - i) % s] for j in range(s)] for i in range(s)]
    # First representation puts arbitrary probability uniformly on the
    # six other matchings. Second representation is centered.
    a = Q(1, 1 + beta)
    G = [[0] * 129 for _ in range(129)]
    G[0][0] = 1
    labels = list(product(range(2), range(s), range(s)))

    def entry(x, y, u, v):
        d = int(y == x) - int(y == (x + 1) % s)
        return a * Q(abs(H[u][v]) + d * H[u][v], s * h) + (1 - a) * Q(1, s * s)

    for i, (side, x, u) in enumerate(labels, 1):
        G[0][i] = G[i][0] = Q(1, s)
        for j, (other, y, v) in enumerate(labels, 1):
            if side == other:
                z = Q(int(u == v), s)
                if x != y:
                    z = a * z + (1 - a) * Q(1, s * s)
            else:
                z = entry(y, x, v, u) if side else entry(x, y, u, v)
            check(z >= 0)
            G[i][j] = z
    check(all((240 * v).denominator == 1 for row in G for v in row))
    check_psd_integer([[int(240 * v) for v in row] for row in G])
    for x in range(s):
        for y in range(s):
            check(
                all(sum(entry(x, y, u, v) for u in range(s)) == Q(1, s) for v in range(s))
            )
            check(
                all(sum(entry(x, y, u, v) for v in range(s)) == Q(1, s) for u in range(s))
            )

    def event(y):
        return sum(entry(0, y, u, v) for u, v in product(range(s), repeat=2) if H[u][v] > 0)

    check(event(0) - event(1) == a == Q(1, 5))
    return dict(
        support=tests, list_residual=str(residual), off_diagonal=good, gram_gap=str(a)
    )


def scale_checks():
    # Symbolic exponents only. N itself is vast, so P and n are not
    # materialized. Check inequalities after dividing out common powers.
    gamma = Q(1, 1 << 14)
    cases = 0
    for xi in (Q(1, 3), Q(1, 8), Q(1, 1000), Q(1, 10**20)):
        alpha, d0 = xi / 100, xi / 800
        kap = d0 * gamma**16
        eta = kap**4
        L = -((-2) // kap)
        N = 100 * (L + 3)
        check((L - 1) * kap < 2 <= L * kap and d0 + L * kap > 1)
        check(N - 100 * L == 300 and 2 * d0 < alpha and 4 * alpha < xi)
        check(2 / d0 * (kap + kap**2 + kap / 4) <= 5 * gamma**16)
        check(2 * kap**2 + 5 * gamma**8 + 2 * gamma**20 < 8 * gamma**8)
        check(8 * gamma**8 + 12 * gamma**4 < gamma / 4 and eta < gamma / 4)
        check(2 * gamma < Q(1, 128) < Q(1, 6))
        # At log2 P=8N and later, one power of P covers the
        # weak-design constant and the input endpoint ratio.
        for u in (8 * N, 32 * N, 128 * N):
            logn = u * N
            check((u - 1) * N > u * (100 * L + 299) - 1)
            check((8 * u + 1) * (N + 1) >= logn)
            check(N + 2 + logn.bit_length() + 16 * u + 2 < 24 * u)
            check(28 * u + 8 < 36 * u and 36 * u + 4 < 100 * u - 7)
            check(logn.bit_length() + 1 < u and 101 * u < (u - 1) * N)
            check(4 * u + 32 < 8 * u and 3 * u + 2 < 4 * u)
            cases += 1
    check(cases == 12)
    return cases


def main():
    results = {}
    for test in (
        fields_and_lists,
        entropy_projection,
        small_tree,
        hash_and_coherence,
        peeling_check,
        quantum_tag,
        code_and_gram,
        shifts,
        split_povm,
        bell_experiment,
        inner_controls,
        barriers,
        scale_checks,
    ):
        results[test.__name__] = test()
    check(len(results) == 13)
    print(json.dumps(results, sort_keys=True, indent=2))
    print("PASS - exact finite checks only")


if __name__ == "__main__":
    main()
