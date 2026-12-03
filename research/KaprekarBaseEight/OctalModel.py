"""Integer arithmetic for the base-eight Kaprekar digit counts."""

from itertools import accumulate


def offset(h):
    return (h[6] - h[1], h[5] - h[2], h[4] - h[3])


def coords(h):
    return (*h[:4], h[7])


def expand(d, p):
    q, x, y, u, z = p
    return (q, x, y, u, u + d[2], y + d[1], x + d[0], z)


def correction(lo, hi):
    c = [0] * 8
    for i, a in ((lo, -1), (lo - 1, 1), (7 - hi, -1), (8 - hi, 1)):
        c[i] += a
    return tuple(c)


OFFSETS = sorted(
    {offset(correction(i, j)) for j in range(1, 8) for i in range(1, j + 1)}
)


def step(h):
    n = sum(h)
    ts = sorted(min(v, n - v) for v in accumulate(h[:-1]))
    m = (0,) + tuple(reversed([v - k for k, v in zip([0] + ts, ts)]))
    ds = [i for i in range(1, 8) if m[i]]
    if not ds:
        return (n, 0, 0, 0, 0, 0, 0, 0)
    c = correction(ds[0], ds[-1])
    r = [m[7]] + [m[i] + m[7 - i] for i in (1, 2, 3)]
    return tuple(
        e + v for e, v in zip(c, (*r, *reversed(r[1:]), r[0] + n - 2 * ts[-1]))
    )


def orbit(h, p):
    ans = []
    for _ in range(p):
        assert h not in ans, (h, p, ans)
        ans.append(h)
        h = step(h)
    assert h == ans[0], (ans, p, h)
    return tuple(ans)


RAY_SEEDS = (
    (2, lambda t: (1, t, t + 1, t, t, t, t + 2, t)),
    (2, lambda t: (1, 0, 2 * t + 2, 0, 0, 2 * t + 1, 2, t + 1)),
    (3, lambda t: (1, t - 1, 0, 1, 0, 1, t, 0)),
    (5, lambda t: (1, t - 1, t + 2, t + 1, t + 1, t + 1, t + 1, t)),
    (5, lambda t: (1, t + 1, t + 2, t + 1, t + 1, t + 1, t + 3, t)),
    (6, lambda t: (1, t - 1, t + 1, t + 1, t + 1, t, t + 1, t)),
    (9, lambda t: (1, t + 1, t + 1, t, t, t, t + 3, t)),
    (12, lambda t: (1, t + 1, t + 1, t + 1, t + 1, t, t + 3, t)),
)
SPECIAL_SEEDS = (
    (1, (0, 0, 1, 0, 0, 1, 0, 0)),
    (3, (1, 0, 0, 0, 0, 0, 0, 1)),  # Width two with the fixed-width convention.
    (5, (0, 1, 0, 0, 0, 0, 1, 2)),
    (2, (0, 0, 1, 0, 3, 0, 0, 1)),
    (4, (0, 1, 0, 1, 0, 2, 0, 1)),
    (4, (1, 0, 1, 1, 1, 0, 2, 1)),
    (7, (1, 0, 0, 2, 1, 1, 1, 1)),
    (4, (1, 1, 2, 0, 0, 1, 3, 1)),
    (5, (1, 0, 0, 3, 2, 1, 1, 1)),
    (5, (1, 0, 1, 2, 2, 0, 2, 1)),
    (4, (1, 0, 3, 1, 1, 2, 2, 1)),
    (4, (1, 0, 2, 2, 2, 1, 2, 2)),
)


def standard():
    # Each family is a sequence of phase maps t -> first + (t-1)*slope.
    rays = []
    for period, seed in RAY_SEEDS:
        a, b = [orbit(seed(t), period) for t in (1, 2)]
        phases = [(h, tuple(j - i for i, j in zip(h, g))) for h, g in zip(a, b)]
        for t in (3, 5, 100):
            assert [
                tuple(i + (t - 1) * j for i, j in zip(h, s)) for h, s in phases
            ] == list(orbit(seed(t), period))
        rays.append(tuple(phases))
    points = [orbit(s, p) for p, s in SPECIAL_SEEDS]
    return rays, points
