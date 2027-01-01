import FastLDMI.Execution.Subcall.Upper

/-! # Identifying the actual upper controller at the fixed installation -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Subcalls
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

open Concrete Spiral Tier.Emit
variable [Field K] [DecidableEq K] {data : Label m i} {b : ℕ}

def dispatch (g : Hardware) (v : g.Valid) (h : Geometry m i N u data)
    (s : Finder.Tied.Source K) (x : Controls b N m i data.M) :
    Upper (g.dispatch v h s x) := by
  let r := resize x.slots_ok (g.raw K h x)
  let find := Platter.Concrete.search (g.plan m i N x.useTies s)
    (ordinal _) (ordinal _) v.functional x.width
  let t : Marked.Handler (Term m i) (Fin i) K :=
    Summit.handler g.kernels (both m i) data.M x.maxDepth h.size.pos
  let c := strip (Marked.control g.kernels t (r.side (Platter.procedure find)))
  exact Upper.clear (Upper.make c data r find rfl)

def device (g : Hardware) (v : g.Valid) (h : Geometry m i N u data)
    (s : Finder.Tied.Source K) : Upper (g.device v h s) :=
  Upper.staged (stamp g.threshold N m i data.M) (g.dispatch v h s)
    (dispatch g v h s)

end
end FastLDMI.Subcalls
