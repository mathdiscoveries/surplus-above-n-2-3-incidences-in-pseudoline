#!/usr/bin/env python3
"""Checks of finite ingredients of the written proof in proof.md.

No proof depends on this program. It does not test the limit argument of
proof.md, and it does not test the theorem itself. It reads no files.

Check 1, Lemma 4.2. The numbers d_m are computed as fractions, with d_0 = 0,
    d_1 = 32/45 and -d_m > 2/(3 m^2) for m = 2, ..., 500. Two truncated
    Fourier series are compared with their functions in floating point.
Check 2a, the randomized-rank inequality of Section 7. Finitely supported
    measures in floating point, in three separate groups: a grid, a second
    group, and regular polygons. The second group has one measure in two forms,
    with a double weight on one direction and with that direction listed twice,
    and nine inputs with clustered directions. The numbers count inputs.
Check 2b, Lemma 4.2, parts (2) and (3). Other measures, also in floating
    point: random ones, and nearly uniform ones for which the right side of
    the bound in part (3) is less than 1.
Check 3, Lemmas 2.3, 3.1 and 6.1. Fractions only, with k = 10 in Lemma 3.1.
    One representative of each commutation class of simple wiring diagrams
    with 3, 4, 5 or 6 wires, and five wiring diagrams with larger crossings.
Check 4, Section 6 and Lemma 5.1. The constants as fractions. In floating
    point, the inequality of Lemma 5.1 for hat weights with k = 10 at random
    slopes, multiplicity 2 or 3, and random class angles with S(v) < tau.
"""

# Standard Library
from collections import Counter
from fractions import Fraction
import itertools
import math

# Third Party
import numpy as np

TOL = 1e-11
K = 10  # The number k of Section 3 in Checks 3 and 4.


def d(m):
    """The integral of sin(u) (cos(2u) + 1/3) cos(2mu) over [0, pi]."""
    def c(k):
        return Fraction(2, 1 - 4 * k * k)

    return (c(m + 1) + c(m - 1)) / 2 + c(m) / 3


def check_fourier():
    assert d(0) == 0 and d(1) == Fraction(32, 45)
    for m in range(2, 501):
        assert -d(m) > Fraction(2, 3 * m * m)

    m = np.arange(1, 2001)
    u = np.linspace(0, np.pi, 400, endpoint=False)
    f = np.abs(np.sin(u)) * (np.cos(2 * u) + 1 / 3)
    series = 2 / np.pi * np.cos(2 * np.outer(u, m)) @ [float(d(k)) for k in m]
    assert np.max(np.abs(f - series)) < 3e-4

    eps = 0.05
    triangle = 2 * np.maximum(0, 1 - np.minimum(u, np.pi - u) / (2 * eps))
    coefs = np.sin(2 * m * eps)**2 / (np.pi * eps * m**2)
    series = 4 * eps / np.pi + 2 * np.cos(2 * np.outer(u, m)) @ coefs
    assert np.max(np.abs(triangle - series)) < 4e-3
    print('Check 1 passed: d_m as fractions for m <= 500, '
          'two truncated series in floating point')


def rank_value(angles, weights):
    """E[cos^2(t - s)] for the randomized ranks s, t of a finite measure.

    Equal angles are merged first. The pair law has the weights
    |sin(a - b)| w(a) w(b). Its marginal cuts [0, pi) into intervals, one for
    each direction in increasing order, and s, t are uniform on them.
    """
    mass = Counter()
    for angle, weight in zip(angles, weights):
        mass[angle] += weight
    ang = np.array(sorted(mass))
    w = np.array([mass[a] for a in sorted(mass)], dtype=float)
    pairs = np.abs(np.sin(ang[:, None] - ang)) * np.outer(w, w)
    pairs /= pairs.sum()
    ends = np.pi * np.concatenate([[0], np.cumsum(pairs.sum(axis=1))])
    half = np.diff(ends) / 2
    mean = np.exp(1j * (ends[1:] + ends[:-1])) * np.sinc(2 * half / np.pi)
    return (1 + float(np.real(mean.conj() @ pairs @ mean))) / 2


def check_rank_inequality():
    grid = []
    for k, parts, pool in [(2, 12, (1, 2, 3, 5)), (3, 12, (1, 2, 3, 5)),
                           (4, 8, (1, 2, 3)), (5, 7, (1, 2)), (6, 8, (1, 2))]:
        inputs = list(itertools.product(
            itertools.combinations(range(parts), k),
            itertools.product(pool, repeat=k)))
        step = max(1, len(inputs) // 1500)
        for chosen, weights in inputs[step - 1::step]:
            grid.append(rank_value([a * math.pi / parts for a in chosen],
                                   weights))

    third = math.pi / 3
    special = [rank_value([0, third, 2 * third], [2, 1, 1]),
               rank_value([0, 0, third, 2 * third], [1, 1, 1, 1])]
    assert abs(special[0] - special[1]) < TOL
    for h in (1e-1, 1e-3, 1e-6):
        special += [rank_value([0, h, 2 * h], [1, 2, 1]),
                    rank_value([0, h, 3 * h, 7 * h], [1, 5, 2, 1]),
                    rank_value([j * h for j in range(6)], [1] * 6)]

    polygons = [rank_value([j * math.pi / k for j in range(k)], [1] * k)
                for k in (2, 3, 4, 6, 12, 50, 200)]
    assert all(a < b for a, b in zip(polygons, polygons[1:]))

    for name, values in [('grid', grid), ('two forms, clusters', special),
                         ('regular polygons', polygons)]:
        assert max(values) <= 1 / 3 + TOL
        print(f'Check 2a passed: {name}, {len(values)} inputs, '
              f'largest value {max(values):.8f}')


def distance(u, c):
    """Distance of u and c modulo pi."""
    u = np.abs(u - c) % np.pi
    return np.minimum(u, np.pi - u)


def psi(u, eps):
    """The function psi_eps of Lemma 4.2."""
    total = sum(2 * np.maximum(0, 1 - distance(u, c) / (2 * eps))
                for c in (np.pi / 2, np.pi / 3, 2 * np.pi / 3))
    return np.minimum(1, total)


def isotropic(angles, weights):
    """Angles and weights of the measure in isotropic position."""
    v = np.stack([np.cos(angles), np.sin(angles)], axis=1)
    for _ in range(300):
        norms = np.linalg.norm(v, axis=1)
        low_high, axes = np.linalg.eigh((v.T * (weights / norms)) @ v)
        scale = np.prod(low_high)**0.25 / np.sqrt(low_high)
        v = v @ (axes * scale) @ axes.T
        if low_high[1] - low_high[0] < 1e-13 * low_high.sum():
            break
    new = weights * np.linalg.norm(v, axis=1)
    return np.arctan2(v[:, 1], v[:, 0]) % np.pi, new / new.sum()


def check_isotropic_inequality():
    rng = np.random.default_rng(2026)
    eps = 0.02
    random = [(rng.uniform(0, np.pi, k), np.exp(rng.normal(0, 2.5, k)))
              for k in (2, 3, 4, 5, 6, 10) for _ in range(150)]
    uniform = [(np.pi * (np.arange(k) + rng.uniform(-0.3, 0.3, k)) / k,
                rng.uniform(0.8, 1.2, k))
               for k in (100, 200) for _ in range(50)]
    for name, measures in [('random', random), ('nearly uniform', uniform)]:
        values, bounds = [], []
        for angles, weights in measures:
            a, w = isotropic(angles, weights)
            assert abs(w @ np.exp(2j * a)) < 1e-9
            diff = a[:, None] - a
            pairs = np.abs(np.sin(diff)) * np.outer(w, w)
            total = pairs.sum()
            assert 4 / (3 * np.pi) - TOL <= total <= 2 / np.pi + TOL
            pairs /= total
            eta = -float(np.sum(pairs * np.cos(2 * diff))) - 1 / 3
            assert eta >= -TOL
            bound = 9 * eps + 27 / (4 * eps) * eta
            assert np.sum(pairs * psi(diff, eps)) <= bound + 1e-8
            values.append(1 / 3 - eta / 2)
            bounds.append(bound)
        if name == 'nearly uniform':
            assert max(bounds) < 1
        print(f'Check 2b passed: {name}, {len(values)} inputs, largest '
              f'E[cos^2] {max(values):.8f}, right sides of (3) from '
              f'{min(bounds):.3f} to {max(bounds):.3f}')


def simple_classes(n):
    """One representative of each commutation class of simple diagrams.

    A simple wiring diagram is a sequence of exchanges of neighbours that
    turns (0, ..., n-1) into (n-1, ..., 0), each pair being exchanged once.
    Exchanging two consecutive steps at distant positions gives another
    sequence of the same class. A class is recorded by its set of crossings
    (a, b, wires below). In the tiling of Lemma 2.3 these are the
    parallelograms. The search extends every partial class by every possible
    next step and keeps the first sequence found for each.
    """
    layer = {frozenset(): (tuple(range(n)), ())}
    for _ in range(n * (n - 1) // 2):
        longer = {}
        for tiles, (order, steps) in layer.items():
            for i in range(n - 1):
                a, b = order[i:i + 2]
                if a < b:
                    new = tiles | {(a, b, frozenset(order[:i]))}
                    longer.setdefault(new, (
                        order[:i] + (b, a) + order[i + 2:],
                        steps + ((i, 2),)))
        layer = longer
    return [steps for _, steps in layer.values()]


def check_diagram(n, steps, k=K):
    """The statements of Lemmas 2.3, 3.1 and 6.1 for one wiring diagram.

    A step (i, r) reverses the r wires at the positions i, ..., i + r - 1.
    """
    t = [Fraction(2 * j + 1, 2 * n) for j in range(n)]
    hats = [[max(Fraction(0), 1 - k * abs(x - Fraction(p, k))) for x in t]
            for p in range(k + 1)]
    for j in range(n):
        assert sum(hat[j] for hat in hats) == 1
        assert sum(p * hat[j] for p, hat in enumerate(hats)) == k * t[j]

    def path(order):
        heights = [Fraction(0)]
        for wire in order:
            heights.append(heights[-1] + t[wire] / n)
        return heights

    order = list(range(n))
    low = path(order)
    assert low == [Fraction(a * a, 2 * n * n) for a in range(n + 1)]
    pairs, area = set(), Fraction(0)
    for i, r in steps:
        block = order[i:i + r]
        assert r >= 2 and block == sorted(block)
        # The square of the main diagonal, which is the diameter.
        assert r * r + sum(t[j] for j in block)**2 <= 2 * r * r
        for j, l in itertools.combinations(block, 2):
            assert (j, l) not in pairs
            pairs.add((j, l))
            gap = t[l] - t[j]
            area += gap / n**2
            # The gradients (x_p, y_p) of the potentials f_p on the tile.
            y = [(hat[l] - hat[j]) / gap for hat in hats]
            x = [hat[j] - t[j] * s for hat, s in zip(hats, y)]
            assert all(a * a + b * b <= (2 * k + 1)**2 for a, b in zip(x, y))
            assert (sum(x), sum(y)) == (1, 0)
            assert sum(p * a for p, a in enumerate(x)) == 0
            assert sum(p * b for p, b in enumerate(y)) == k
            for p, q in itertools.combinations(range(k + 1), 2):
                minor = hats[p][j] * hats[q][l] - hats[p][l] * hats[q][j]
                assert minor >= 0
                assert (x[p] * y[q] - y[p] * x[q]) * gap == minor
        order[i:i + r] = block[::-1]
        high = path(order)
        assert all((a < b) if i < m < i + r else (a == b)
                   for m, (a, b) in enumerate(zip(low, high)))
        low = high
    assert order == list(range(n))[::-1]
    assert len(pairs) == n * (n - 1) // 2
    assert area == Fraction(n * n - 1, 6 * n * n)

    sizes = Counter(r for _, r in steps)
    assert sizes[2] >= 3 + sum((r - 3) * c for r, c in sizes.items() if r > 3)
    assert sum(r * c for r, c in sizes.items()) < 6 * sizes[2] + 3 * sizes[3]
    return dict(sizes)


def complete(n, steps):
    """Continue the given steps by exchanges of two neighbours."""
    order = list(range(n))
    for i, r in steps:
        order[i:i + r] = order[i:i + r][::-1]
    steps = list(steps)
    while order != list(range(n))[::-1]:
        i = next(i for i in range(n - 1) if order[i] < order[i + 1])
        order[i:i + 2] = order[i:i + 2][::-1]
        steps.append((i, 2))
    return steps


def check_diagrams():
    counts = []
    for n in (3, 4, 5, 6):
        classes = simple_classes(n)
        counts.append(len(classes))
        for steps in classes:
            check_diagram(n, steps)
    assert counts == [2, 8, 62, 908]
    print(f'Check 3 passed: one representative of each of the {sum(counts)} '
          f'commutation classes for n = 3, 4, 5, 6 {counts}')

    # The first steps, and the number of crossings of each size in the end.
    for n, first, sizes in [
            (6, [(0, 3), (3, 3)], {3: 2, 2: 9}),
            (7, [(0, 4), (4, 3)], {4: 1, 3: 1, 2: 12}),
            (8, [(0, 4), (4, 4)], {4: 2, 2: 16}),
            (9, [(1, 4), (5, 3), (0, 2)], {4: 1, 3: 1, 2: 27}),
            (9, [(0, 3), (3, 3), (6, 3), (2, 2), (5, 2)], {3: 3, 2: 27})]:
        assert check_diagram(n, complete(n, first)) == sizes
    print('Check 3 passed: five diagrams with crossings of size 3 or 4')


def check_constants():
    eps, eta0 = Fraction(1, 10**3), Fraction(1, 10**6)
    k, gamma = 10**11, Fraction(1, 10**11)
    tau = eps**2 / 100
    loss = Fraction(16, 3 * k) + 2 * gamma
    assert loss == Fraction(22, 3 * 10**11) < Fraction(8, 10**11)
    bad = 9 * eps + 27 / (4 * eps) * eta0 + Fraction(4, k) + gamma
    assert bad == Fraction(1575000005, 10**11) < Fraction(1, 48)
    margins = eta0 - loss, tau / 48 - loss
    assert margins == (Fraction(149989, 15 * 10**10),
                       Fraction(27, 2 * 10**11))
    assert min(margins) > Fraction(1, 10**10)
    for n in range(3, 200):
        assert Fraction(n, 3) + 2 > math.ceil(Fraction(n, 3)) + 1
    print('Check 4 passed: constants as fractions, margins about '
          f'{float(margins[0]):.4e} and {float(margins[1]):.4e}, '
          'both more than 1e-10')


def random_vertex(rng, r, eps):
    """Hat weights of r slopes in the K + 1 classes, and class angles.

    Half of the slopes, on average, are very close to a multiple of 1/K, so
    that one of their two classes has a small weight. A class gets an angle
    close to the direction of the wire with the largest weight in it. It gets
    an arbitrary angle if all its weights are small.
    """
    small = eps**2 / 300
    node = rng.integers(0, K + 1, r)
    shift = np.where(rng.random(r) < 0.5, rng.uniform(0, small, r),
                     rng.random(r))
    slopes = (node + np.where(node < K, shift, -shift)) / K
    weights = np.maximum(0, 1 - np.abs(K * slopes[:, None] - np.arange(K + 1)))
    turn = rng.choice([-1, 1]) * np.pi / r
    directions = rng.uniform(0, np.pi) + turn * rng.permutation(r)
    angles = directions[weights.argmax(axis=0)]
    angles += rng.normal(0, eps / 40, K + 1)
    free = weights.max(axis=0) <= small
    angles[free] = rng.uniform(0, np.pi, free.sum())
    return weights, angles


def check_low_multiplicity():
    """The inequality of Lemma 5.1 for random slopes and class angles.

    As in Section 5, wire i has the weight phi_p(t_i) in class p, and all
    wires at the vertex use the same angle b_p for class p. The slopes and
    the angles are chosen at random and do not come from an arrangement.
    """
    rng = np.random.default_rng(777)
    for r, eps in itertools.product((2, 3), (0.001, 0.005, 0.009)):
        hits, shared, least = 0, 0, math.inf
        for _ in range(2000):
            weights, angles = random_vertex(rng, r, eps)
            assert np.all(np.abs(weights.sum(axis=1) - 1) < TOL)
            assert np.all(np.count_nonzero(weights, axis=1) <= 2)
            z = weights @ np.exp(2j * angles)
            surplus = np.sum(1 - np.abs(z)**2) + abs(z.sum())**2
            if surplus >= eps**2 / 100:
                continue
            hits += 1
            shared += np.any(np.count_nonzero(weights, axis=0) > 1)
            values = weights @ psi(angles[:, None] - angles, eps) @ weights.T
            least = min(least, values.sum() - np.trace(values))
        assert hits >= 100 and shared >= 10 and least >= 1
        print(f'Check 4 passed: multiplicity {r}, eps = {eps}, S(v) < tau '
              f'for {hits} of 2000 random inputs, {shared} of them with a '
              f'class shared by two wires, least sum {least:.6f}')


if __name__ == '__main__':
    check_fourier()
    check_rank_inequality()
    check_isotropic_inequality()
    check_diagrams()
    check_constants()
    check_low_multiplicity()
    print('All checks passed.')
