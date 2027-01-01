import FastLDMI.Execution.Steps.Gale

/-!
# Primitive interpretations of scan and price-forest code

* `Steps.scan_iff`, `Steps.micro_iff` and their event-count bounds apply
  to all programs, including those cast along specification equalities.
* `Steps.forest_step` specializes to one entire price-forest update.
* `Steps.ActiveRow.search_exact` and `search_spec` give the complete
  first-contact computation with two in-place arrays, including labels.
* `Gale.displayTraced_eq` identifies the incoming charge and the answer
  at the call site where the original search is used.
-/
