"""Exact halfspace clipping in the nonnegative homogeneous orthant.

A ray (t,x0,...,x5) with t>0 describes a point x/t. A ray with t=0 is
a recession direction. Each bit mask records tight input inequalities.
"""

from math import gcd
from operator import mul


def dot(a, b):
    return sum(map(mul, a, b))


class Cone:
    def __init__(self, rays, faces, next_bit, conditions):
        self.rays = rays
        self.faces = faces
        self.next_bit = next_bit
        self.conditions = conditions

    @classmethod
    def orthant(cls, n):
        rays = [tuple(int(j == i) for j in range(n)) for i in range(n)]
        faces = [((1 << n) - 1) ^ (1 << i) for i in range(n)]
        return cls(rays, faces, 1 << n, tuple(rays))

    def cut(self, f):
        values = [dot(f, r) for r in self.rays]
        if min(values) >= 0:
            return self
        zero = [i for i, v in enumerate(values) if v == 0]
        pos = [i for i, v in enumerate(values) if v > 0]
        neg = [i for i, v in enumerate(values) if v < 0]
        bit = self.next_bit
        rays = [self.rays[i] for i in pos + zero]
        faces = [self.faces[i] for i in pos] + [self.faces[i] | bit for i in zero]
        for i in pos:
            for j in neg:
                face = self.faces[i] & self.faces[j]
                # The minimal common face is a two-dimensional face exactly
                # when these are its only two extreme rays.
                if any(
                    k != i and k != j and m & face == face
                    for k, m in enumerate(self.faces)
                ):
                    continue
                alpha, beta = -values[j], values[i]
                raw = tuple(
                    alpha * x + beta * y for x, y in zip(self.rays[i], self.rays[j])
                )
                divisor = gcd(*raw)
                rays.append(tuple(x // divisor for x in raw))
                faces.append(face | bit)
        if not any(r[0] for r in rays):
            return None
        return Cone(rays, faces, bit << 1, self.conditions + (f,))

    def contains(self, other):
        return all(dot(f, r) >= 0 for f in self.conditions for r in other.rays)

    def integer_witness(self):
        for r in self.rays:
            if r[0] and all(x % r[0] == 0 for x in r[1:]):
                return tuple(x // r[0] for x in r[1:])
        return None
