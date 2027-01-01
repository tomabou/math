"""Examples used by the numerical and exact checks."""
import json

from rank2 import Field, Solver, Transfer, symbolic_rank


def chain(m):
    """An all-active transfer equal to -(x_1 ... x_m)^2."""
    assert m >= 2
    C = [[0]*(2*m) for i in range(2*m)]
    for k in range(1, m-1):
        C[2*k][2*k+2] = 1
        C[2*k+3][2*k+1] = 1
    C[1][2] = 1
    C[3][0] = -1
    C[-2][-1] = 1
    return C, [0, 1]*m, [1, 0]*m, (2,)*m


def staircase(m):
    """A transfer x_1...x_m, with neither side initially all active."""
    C = [[int(i == j+1) for j in range(m)] for i in range(m)]
    return C, [0]*(m-1)+[1], [1]+[0]*(m-1), (1,)*m


def cancellation(m):
    """Two traversals in opposite order with equal commuting words."""
    C = [[0]*(2*m) for i in range(2*m)]
    for k in range(m-1):
        C[2*k+2][2*k] = 1
        C[2*k+1][2*k+3] = 1
    return C, [0, -1]+[0]*(2*m-4)+[1, 0], [1]+[0]*(2*m-2)+[1], (2,)*m


def delayed_edge(m):
    """A zero transfer that can take m mediators to expose a specified edge."""
    assert m >= 3
    n = m+2
    C = [[0]*(2*n) for _ in range(2*n)]
    for k in range(m):
        for l in range(k+1, m):
            C[2*k+1][2*l] = 1
            C[2*l+1][2*k] = -1
        for i in (m, m+1):
            h = 1 + int(i == m+1 and k == m-1)
            C[2*i+1][2*k] = h
            C[2*k+1][2*i] = -h
    C[0][3], C[2][1] = 1, -1
    for i in range(2, m):
        j = 0 if i == 2 else i-1
        C[2*i][2*j] = 1
        C[2*j+1][2*i+1] = 1
    return C, [0, 1]*n, [1, 0]*n, (2,)*n


def make_transfer(data, F):
    C, a, b, dims = data
    def conv(v):
        return [F.scalar(z) for z in v]
    return Transfer([conv(row) for row in C], conv(a), conv(b), dims, F)


def linearize(data):
    """The bordered transfer numerator as a linear determinant."""
    C, a, b, dims = data
    n = len(a)
    A0 = [[int(i == j) for j in range(n)]+[b[i]] for i in range(n)]
    A0.append([0]*(n+1))
    terms = []
    start = 0
    for d in dims:
        M = [[0]*(n+1) for _ in range(n+1)]
        for j in range(start, start+d):
            for i in range(n):
                M[i][j] = -C[i][j]
            M[n][j] = -a[j]
        start += d
        terms.append(M)
    return {"A0": A0, "terms": terms}


if __name__ == "__main__":
    for fun, m in ((chain, 7), (staircase, 6), (cancellation, 6)):
        T = make_transfer(fun(m), Field(m))
        solver = Solver()
        y = solver.solve(T)
        print(fun.__name__, "zero" if y is None else f"point = {y}", solver.counts)
    print(json.dumps(symbolic_rank(**linearize(chain(7))), indent=2))
