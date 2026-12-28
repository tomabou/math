# Changes to the bounded coefficient rank project

The version numbers here refer to the Lean package. [Hexagon 2612.09187](https://hexagonmath.org/2612.09187) maintains a separate history for the paper.

## 0.2.0

### Reading the proof

- Revised the [English paper](paper/main.pdf) and added a [full Japanese translation](paper/main-ja.pdf). Both preserve the principal result, section order, numbered mathematical statements, equations (1)–(14) and bibliography of [version 1](https://hexagonmath.org/2612.09187v1).
- Added a guide before Sections 6–7. A three-variable example distinguishes an improvement in the observation count from an increase in rank. The proof explains how decreasing support permits a change of objective and how a saturated center restores the original objective.
- Separated the two uses of well-quasi-ordering. One concerns pivot positions at a fixed degree and the other concerns divisibility of leading monomials as the degree changes. Worked examples and short proofs of the required combinatorial facts accompany the argument.
- Expanded the cost and height estimates and the discussion of the formal statement. The [page and declaration index](docs/Lean-map-ja.md) relates both editions to the Lean sources.

### Formalization and reproducibility

- Added [22 theorems on the worked examples](ReadingExamples.lean) and [120 declaration checks](scripts/CheckNames.lean) to the [verification procedure](docs/Verification.md).
- Retained the 94 earlier Lean modules, including [the main theorem](Main.lean#L59-L77), without changes. Lean and mathlib remain at 4.28.0. The proof of the main theorem is independent of the new examples.
- Added a [paper build script](scripts/build-paper.py) for both PDFs and the single-source Hexagon archive.

## 0.1.0

[Initial formalization](https://github.com/tomabou/math/tree/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank) and [first paper](https://hexagonmath.org/2612.09187v1). The project covers the deterministic algorithm over arbitrary fields and the bit bounds and binary arithmetic over the rationals.
