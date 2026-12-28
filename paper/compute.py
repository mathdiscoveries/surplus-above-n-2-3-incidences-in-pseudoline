"""Check the numbers of the text and the example of the first figure."""

# Standard Library
from fractions import Fraction as Q
from math import cos, pi, sin

# First Party
from ouropen_emit import Emitter

# first position (from 0) and size of each crossing of the six wires
SIX = ((2, 2), (0, 3), (2, 3), (1, 2), (4, 2), (2, 3), (0, 3))


def run(n, crossings):
    """Carry out a wiring diagram and return the sizes of its crossings."""
    order, met, sizes = list(range(1, n + 1)), set(), []
    for first, size in crossings:
        block = order[first:first + size]
        assert size >= 2 and block == sorted(block)
        pairs = {(i, l) for i in block for l in block if i < l}
        assert not pairs & met
        met |= pairs
        order[first:first + size] = block[::-1]
        sizes.append(size)
    assert order == list(range(n, 0, -1)) and len(met) == n*(n - 1)//2
    return sizes


def tiles(n):
    """Total area of the parallelograms."""
    return sum(Q(l - i, n**3) for i in range(1, n + 1)
               for l in range(i + 1, n + 1))


def sine(j):
    """Integral of sin(u) cos(2ju) over [0, pi]."""
    return Q(-2, 4*j*j - 1)


def coefficient(m):
    """The number d_m of the kernel lemma."""
    return (sine(m + 1) + sine(m - 1))/2 + sine(m)/3


def integral(f, steps=2000):
    """Midpoint rule on [0, pi]."""
    return sum(f((j + .5)*pi/steps) for j in range(steps))*pi/steps


def small_multiplicities():
    """Largest multiplicity reached by the two known inequalities."""
    a, b, share, r = Q(5, 7), Q(4, 7), Q(5, 14), 2
    while True:
        second = {2: Q(1), 3: Q(3, 2)}.get(r, Q(15, 2) - 2*r)
        if r - share*r*(r - 1) < a*(3 - r) + b*second:
            return r - 1
        r += 1


def main():
    out = Emitter()
    sizes = run(6, SIX)
    out.emit('quad_incidences', sum(sizes),
             note='Incidences of the six lines through four points')
    out.check('langer', sum(sizes) == 6*6//3 + 6)
    out.check('sizes', sorted(sizes) == [2, 2, 2, 3, 3, 3, 3])
    out.check('area', all(tiles(n) == Q(1, 6) - Q(1, 6*n*n)
                          for n in range(2, 40)))
    out.check('zero', coefficient(0) == 0)
    out.check('negative', all(coefficient(m) < -Q(1, 6*m*m)
                              for m in range(2, 200)))
    out.check('integral', all(abs(integral(
        lambda u: sin(u)*(cos(2*u) + 1/3)*cos(2*m*u)) - coefficient(m)) < 1e-4
        for m in range(8)))
    out.check('margin', Q(1, 12) - Q(1, 16) - Q(1, 96) == Q(1, 96))
    out.check('known_inequalities', small_multiplicities() == 6)
    out.check('plane', all((q*q + q + 1)*(q + 1)*q
                           == (q*q + q + 1)*(q*q + q) for q in range(2, 50)))
    out.save()


if __name__ == '__main__':
    main()
