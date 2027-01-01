"""Run with python3 ARCHIVE.zip or with python3 . after extraction."""
import argparse
import json
import os
import sys

# Works both in an ordinary directory and via the standard library zipimport.
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "solver"))


def is_int_list(v):
    return isinstance(v, list) and all(type(x) is int for x in v)


def solve(data, seed=None):
    from weighted import maximum_weight_common_set
    required = {"a", "b", "p"}
    optional = {"weights", "twist_a", "twist_b", "error_bits"}
    if not isinstance(data, dict) or not required <= data.keys():
        raise ValueError("input must be a JSON object with a, b and p")
    extra = data.keys() - required - optional
    if extra:
        raise ValueError("unknown fields: " + ", ".join(sorted(extra)))
    a, b, p = data["a"], data["b"], data["p"]
    if type(p) is not int:
        raise ValueError("p must be a prime integer")
    if not isinstance(a, list) or not isinstance(b, list) or len(a) != len(b):
        raise ValueError("expected two matrices of the same order")
    n = len(a)
    if any(not is_int_list(row) or len(row) != n for row in a + b):
        raise ValueError("expected square integer matrices")
    weights = data.get("weights", [1] * n)
    if not is_int_list(weights) or len(weights) != n:
        raise ValueError("weights must contain n integers")
    ta, tb = data.get("twist_a", []), data.get("twist_b", [])
    for t in (ta, tb):
        if not is_int_list(t) or any(i < 0 or i >= n for i in t) or len(set(t)) != len(t):
            raise ValueError("a twist must contain distinct indices in 0..n-1")
    bits = data.get("error_bits", 32)
    if type(bits) is not int or bits < 1:
        raise ValueError("error_bits must be a positive integer")
    x = maximum_weight_common_set(a, b, weights, ta, tb, p=p, error_bits=bits, seed=seed)
    if x is None:
        return {"set": None, "weight": None}
    return {"set": list(x), "weight": sum(weights[i] for i in x)}


def run_checks(full):
    if not __debug__:
        raise ValueError("tests require assertions. Run without -O")
    import handoff_check
    import check_weighted
    if full:
        for args in [(2, 2, True), (2, 3, False), (2, 5, False), (3, 2, False), (3, 3, False)]:
            handoff_check.verify(*args)
        check_weighted.regressions()
        check_weighted.exhaustive(2, 2, True)
        check_weighted.exhaustive(2, 3, False)
    else:
        # Covers mixed signs, zero weights, a forced negative optimum, and no solution.
        j = [[0, 1], [-1, 0]]
        for weights, expected in [([5, -2], [0, 1]), ([1, -3], []), ([0, 0], [0, 1])]:
            res = solve(dict(a=j, b=j, p=3, weights=weights, error_bits=8), seed=17)
            assert res["set"] == expected and res["weight"] == sum(weights[i] for i in expected)
        sample = dict(a=[[0]], b=[[0]], p=2, weights=[-3], twist_a=[0], error_bits=8)
        assert solve(sample, seed=17) == {"set": None, "weight": None}
        assert solve(dict(sample, twist_b=[0]), seed=17) == {"set": [0], "weight": -3}
        assert solve(dict(a=[], b=[], p=2)) == {"set": [], "weight": 0}
        print("6 smoke tests OK")


def main():
    ap = argparse.ArgumentParser(description="Linear delta-matroid intersection. Input format in README.md.")
    sub = ap.add_subparsers(dest="cmd")
    sub.add_parser("demo", help="run the reproducible example (default)")
    sol = sub.add_parser("solve", help="solve one JSON input over a prime field")
    sol.add_argument("file", help="input file, or - to read standard input")
    chk = sub.add_parser("check", help="run the tests")
    chk.add_argument("--full", action="store_true", help="run both full enumerations")
    args = ap.parse_args()
    try:
        if args.cmd == "check":
            run_checks(args.full)
        elif args.cmd == "solve":
            if args.file == "-":
                data = json.load(sys.stdin)
            else:
                with open(args.file, "r", encoding="utf-8-sig") as fp:
                    data = json.load(fp)
            print(json.dumps(solve(data)))
        else:
            j = [[0, 1], [-1, 0]]
            print(json.dumps(solve(dict(a=j, b=j, p=3, weights=[5, -2]), seed=17)))
    except (ValueError, OSError) as exc:
        ap.error(str(exc))


if __name__ == "__main__":
    main()
