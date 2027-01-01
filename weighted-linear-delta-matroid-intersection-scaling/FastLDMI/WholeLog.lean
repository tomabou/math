import FastLDMI.Audit.Whole.Calls
import FastLDMI.Audit.Whole.Compiled

/-! # A joint operational log at the public input

`Whole.splice` and `Whole.pass` interleave Matoya's actual code runs with
the integer scaling interpreter. `Global.Program.physical_iff_recorded`
identifies the answer and elapsed clock on every skew input.
`Global.Concrete.compiled_fixed` gives uniqueness for any compiled settings.
`Global.Concrete.journals` carries existence and the uniform bound over to
the joint log for the two fixed search templates.
-/
