# Prime-field reference implementation

This is the small-instance Python implementation from the original standalone project. The code in `solver/`, the command-line entry point and the four JSON inputs are preserved. They let a reader run the underlying recovery method without installing Lean or a numerical library.

Use Python 3.10 or newer with assertions enabled. Run these commands from the project directory.

```sh
python3 reference
python3 reference solve reference/examples/signed.json
python3 reference solve reference/examples/unit-weights.json
python3 reference solve reference/examples/empty-set.json
python3 reference solve reference/examples/infeasible.json
python3 reference check
```

The default demonstration uses a fixed seed. It returns `{"set": [0, 1], "weight": 3}` on two equal two-by-two skew matrices with weights $5,-2$. The two singleton minors vanish. The empty set scores zero and the full set scores three.

## Input and output

```json
{
  "p": 3,
  "a": [[0, 1], [-1, 0]],
  "b": [[0, 1], [-1, 0]],
  "weights": [5, -2],
  "twist_a": [],
  "twist_b": [],
  "error_bits": 32
}
```

| Key | Meaning |
|---|---|
| `p` | A prime below $2^{64}$. Entries are reduced modulo this prime. |
| `a`, `b` | Two square integer arrays of the same order satisfying the transpose condition in this field. Nonzero diagonal entries are allowed at $p=2$. |
| `weights` | Optional signed integer array. The default is all ones. |
| `twist_a`, `twist_b` | Optional lists of distinct zero-based indices. Omitted twists are empty. |
| `error_bits` | Positive trial budget, default 32 in the JSON interface. The Python function has its own default when called directly. |

`python3 reference solve -` reads a single JSON object from standard input. A returned `set` is a list of zero-based indices. `[]` is a feasible empty set. The value `null` means that the trials found no set and does not certify infeasibility. With independent sampling the intended failure bound for `error_bits = b` is $2^{-b}$. The demonstration seed only serves reproducibility. Large absolute weights cause large coefficient arrays. Use small, trusted inputs.

## How this relates to the paper

- [weighted.py](solver/weighted.py) changes signs and twists, builds an extension of the input prime field if necessary and compares candidates. A trial may stop the repetition loop early if it attains the unconstrained upper bound.
- [delta_intersection.py](solver/delta_intersection.py) represents twists with auxiliary leaves. The [Lean determinant identity](../Delta/LeafIdentity.lean#L162) connects this encoding to the paired-row determinant. The recursive solver returns to parent coordinates before deciding the second half.
- [poly_kernel.py](solver/poly_kernel.py) supplies polynomial kernel operations. [fast_poly.py](solver/fast_poly.py) implements another multiplication backend with degree grouping, convolution and a replaceable square product.
- [fields.py](solver/fields.py) supplies finite fields and exact rational arithmetic for small tests. The JSON interface accepts prime fields only.
- [handoff_check.py](solver/handoff_check.py) and [check_weighted.py](solver/check_weighted.py) enumerate tiny cases and compare against direct determinants.

The [Lean theorem](../Delta/Main.lean#L50) concerns the finite programs defined in Lean. In particular, the Lean proof uses a fixed-width root representation, one splitting step for uneven multiplication, charged simulation over the base field and a separate cutoff for unbounded weights. The Python code follows a related implementation and has no Lean-certified runtime or equivalence claim.

## Additional checks

```sh
python3 examples/triangle.py
python3 examples/projected.py
python3 reference check --full
```

The [triangle](../examples/triangle.py) checks all 343 labelings against direct six-by-six polynomial determinants. The [projected example](../examples/projected.py) shows how private witnesses are recovered and tests the parity bit on small presentations. The separate [verification record](../VERIFICATION.md) gives the precise enumeration ranges.
