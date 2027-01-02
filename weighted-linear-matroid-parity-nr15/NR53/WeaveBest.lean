import NR53.Weave
import NR53.PairCoverage
import NR53.LooseNumber

/-! Only the number of uncovered units is needed in the support
queries. It is computed by a scalar scan over the actual answer. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Front
open Matrix Finset Skew Skew.Hubs Wedge Fan Rack
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {x : Data F}
  {D : Family F (Fin x.1.1) U} {R : Hubs D H} {g : Fin x.1.1 → Prop}
  {m : Fin x.1.1 → Fin x.1.1} {i j : Fin x.1.1}

def SingleRows (x : Data F) := ∀ i : Fin x.1.1, looseAt x i.val = true → i.val < x.1.2

namespace EndGraph
variable (v : EndGraph R x g m)
include v

end EndGraph
end NR53.Front
