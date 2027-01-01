import FastLDMI.Audit.PrivateBatch.Live

/-!
# Private scratch inside the marked batch

`FastLDMI.Audit.PrivateBatch.accounted` and `evaluated` compares whole execution tapes.
`exact_clock`, `determined` and `realized` give the stronger two-sided
statement for the new procedure itself. `prices` and `whole_interval`
locate and account for the private copy, sweep and result tabulation.
-/
