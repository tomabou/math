import FastLDMI.Audit.MarkedTrace.OrderReply
import FastLDMI.Audit.MarkedTrace.ReplyCount

/-!
# Marked-controller scalar replay

The namespace is `FastLDMI.Audit.MarkedTrace`.

* `ask_exact` traces the 29 scalar instructions preparing the request.
* `boot_exact`, `watch_exact`, `respond_exact` relate each installed
  controller to the output value and events computed on its input.
* `exact_bill` separates scalar instructions from the six possible
  subroutine invocations. `census` maps those very calls to their names.
* `boot_order`, `watch_order`, `respond_order` identify the exact order
  and multiplicities of the calls. An absent search result emits just
  seven scalar events. No pivot, exchange or cache update is invoked.
* `boot_count`, `watch_count`, `hit_count` identify the remaining scalar
  contribution. The array clocks appearing in the last two formulas
  use the per-element implementations in `Weights`, `Load`, `Forward`
  and `Observe`. The hardware routines are charged separately.
* `attempt_iff` composes the two sides of a search attempt with the
  controller's locate relation, which already includes the search cost.

The outer setup instruction and the locate procedure have their own
positions in the calling program and are not part of the service bodies.
-/
