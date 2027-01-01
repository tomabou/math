import FastLDMI.Main
import FastLDMI.Named
import FastLDMI.Statement

/-!
# Deterministic integer-weight linear delta-matroid intersection

The primary result is
`FastLDMI.weighted_linear_delta_matroid_intersection`.
It covers a fixed program per positive ε, every input over every field
with a zero test, the unique output and finite execution log, the
execution cost, and the pointwise upper bound.

Use `FastLDMI.explicit_D25W` for a statement in terms of the two
principal determinants, the signed sum and the list of elapsed charges.
Use `FastLDMI.named_intersection` for arbitrary finite labels with
specified input indexing. Additional checks are in `FastLDMI.ProofChecks`.
-/
