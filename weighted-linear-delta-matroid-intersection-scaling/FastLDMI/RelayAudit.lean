import FastLDMI.Execution.Relay.Pick

/-!
# Exact scalar expansion of the three output arrays in one common movement

In `FastLDMI.Gliding.Columns`, `written_both` proves that each index of
the group and mode arrays is written exactly once. The entries take
eleven or thirteen scalar actions for the two arrays, plus seven loop
actions per entry of each. `pass_cost` identifies the linear term.
`measure_eq` realizes field division with a single boolean zero test.
`choose_eq` and `pick_eq` preserve the values and charges of the actual
selection procedure with all three arrays.
-/
