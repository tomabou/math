import FastLDMI.Audit.Queue.Main
import FastLDMI.Audit.Queue.Probe
import FastLDMI.Audit.Queue.First
import FastLDMI.Audit.Queue.Picks

/-!
# Dynamic scalar interfaces of TS2

* `FastLDMI.Audit.Queue.operate_ok` specializes a tag-only scheduler to
  both modes of the real queue processor. It retains the entire pulse,
  including all control costs. `run_step` describes its recursion without
  any fuel branch. `cut_step` and `addRows_step` expose all list probes,
  and `panels_exact` supplies the two matrix widths by copy cursors.
* `Sampling.concrete` derives a signature row from two explicitly written
  cells and a tabulated tail. The slots and charges agree with the original
  matrix, including the three possible branches of the installed sensor.
* `First.exact` gives the short-circuit cost through the first nonzero
  field element. `Picks.exact` gives the charges of projection and
  candidate collection as a function of the number of selected columns.

These results concern the specified call sites. They do not restrict
arbitrary uses of the generic pulse combinators to an instruction syntax.
-/
