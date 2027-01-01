import FastLDMI.Audit.Tabulate
import FastLDMI.Audit.Pivot

/-!
# Scalar execution of the integral matrix kernels

* Audit.Coefficients.fixed_formula gives one finite integral formula
  independent of the ring and input dimensions. Its conversion to ring
  elements pays the explicit fee from Audit.Coefficients.conversion.
* Audit.Tabulate.exact identifies tabulation with one sequence of writes.
* Audit.Product.run_exact and Audit.Stack.run_exact identify the typed
  multiplication and elimination trees with recursion on actual size
  frames, including their original costs.
* Audit.Static.existence fixes all tables before the field. The lemmas
  product_exact, bank_exact, elimination_exact, pivot_exact in that
  namespace identify the four concrete kernels on these fixed tables
  with the corresponding computations in FastLDMI.MM.

These auxiliary equalities use the existing kernel implementations. They
do not alter any definitions in the execution of the main theorem.
-/
