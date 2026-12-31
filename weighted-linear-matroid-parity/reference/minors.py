"""Check the representation invariant (3.2) at search states on tiny examples.

For every possible m-column subset, compare its rank in the padded input
with the rank of the exchange minor after including every live dummy.
No forest or ring argument is used to evaluate the two ranks.
"""

from itertools import combinations

from check import expected, rank
from parity import Search


class CheckedSearch(Search):
    def __init__(self, matrix, costs, prime):
        super().__init__(matrix, costs, prime, trace=True)
        # The two identity copies are the penalty lines and temporary roots.
        identity = [tuple(int(i == j) for j in range(self.m)) for i in range(self.m)]
        self.columns = list(zip(*matrix)) + identity + identity
        self.states = self.comparisons = 0
        self.previous = None
        self.bases = {}

    def check(self):
        super().check()
        # Prices and forest orientation do not affect the invariant.
        state = tuple(
            (i, self.side[i], tuple(sorted(self.M[i].items()))) for i in sorted(self.M)
        )
        if state == self.previous:
            return
        self.previous = state
        self.states += 1
        real = set(range(self.n + self.m)) | set(self.roots)
        basis = {i for i in real if self.side[i] == 0}
        dummies = set(self.M) - real
        assert len(basis) == self.m
        assert 2 * sum(self.side[d] for d in dummies) == len(dummies)
        for candidate in combinations(sorted(real), self.m):
            if candidate not in self.bases:
                self.bases[candidate] = (
                    rank([self.columns[i] for i in candidate], self.field) == self.m
                )
            test = sorted((basis ^ set(candidate)) | dummies)
            # Use the full alternating minor, including a possible empty one.
            minor = [[self.get(i, j) for j in test] for i in test]
            nonsingular = rank(minor, self.field) == len(test)
            assert nonsingular == self.bases[candidate], (
                basis,
                candidate,
                test,
                self.history,
            )
            self.comparisons += 1


def audit(name, matrix, costs, prime, event):
    search = CheckedSearch(matrix, costs, prime)
    result = search.run()
    assert result == expected(matrix, costs, prime)
    assert search.events[event], search.history
    print(
        name,
        "answer",
        result,
        "states",
        search.states,
        "minor tests",
        search.comparisons,
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O. The tests rely on assertions.")
    audit(
        "four pairs",
        [
            [1, 0, 1, 0, 0, 0, 0, 0],
            [0, 1, 0, 0, 0, 0, 1, 0],
            [0, 0, 0, 1, 1, 0, 0, 0],
            [0, 0, 0, 0, 0, 1, 0, 1],
        ],
        [-5, -4, 4, 1],
        3,
        "augment",
    )
    audit(
        "cancellation",
        [[1, 0, 1, 1], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]],
        [0, 0],
        2,
        "cancellation",
    )
    audit(
        "fork to simple",
        [
            [0, 0, 1, 1, 1, 0, 1, 0],
            [1, 0, 0, 0, 1, 1, 0, 1],
            [0, 1, 1, 0, 0, 1, 0, 1],
            [0, 0, 0, 0, 0, 0, 1, 0],
        ],
        [-1, 0, -1, 0],
        2,
        "renew_FS",
    )
    audit("infeasible", [[1, 1, 0, 0], [0, 0, 1, 1]], [0, 0], 2, "augment")
