import FastLDMI.Execution.Subcall.PaidSearch

/-! # Concrete motion and control procedures have no free tape entries -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Subcalls
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

structure Moves.Funded {W : Type} {f : Motion T I K W} (v : Moves f) : Prop where
  sizes : v.sizes.Funded
  trial : ∀ z, (v.trial z).Funded
  individual : v.individual.Funded
  low : ∀ z, (v.low z).Funded
  high : v.high.Funded
  advance : v.advance.Funded

open Concrete Spiral Tier.Emit
variable [Field K] [DecidableEq K] {data : Label m i} {b : ℕ}

theorem convoy_funded (g : MM.Kernels) (h : Geometry m i N u data) :
    (convoy (K:=K) g h).Funded := by
  constructor
  · exact Translation.graph_funded fun _ => ServiceTime.bind_pos _ _
  · exact fun _ => Translation.graph_funded fun _ => invoke_pos _
  · exact Translation.graph_funded fun _ => invoke_pos _
  · exact fun _ => Translation.graph_funded fun _ => invoke_pos _
  · exact Translation.expr_funded fun _ => ServiceTime.bind_pos _ _
  · exact Translation.graph_funded fun _ => invoke_pos _

theorem dispatch_funded (g : Hardware) (v : g.Valid) (h : Geometry m i N u data)
    (s : Finder.Tied.Source K) (x : Controls b N m i data.M) :
    (dispatch g v h s x).Funded := by
  let r := resize x.slots_ok (g.raw K h x)
  let find := Platter.Concrete.search (g.plan m i N x.useTies s)
    (ordinal _) (ordinal _) v.functional x.width
  let t : Marked.Handler (Term m i) (Fin i) K :=
    Summit.handler g.kernels (both m i) data.M x.maxDepth h.size.pos
  let c := strip (Marked.control g.kernels t (r.side (Platter.procedure find)))
  have e : Positive find := fun _ => ServiceTime.bind_pos _ _
  exact (Upper.make_funded (c:=c) (d:=data) (r:=r) (h:=rfl) e).clear

theorem device_funded (g : Hardware) (v : g.Valid) (h : Geometry m i N u data)
    (s : Finder.Tied.Source K) : (device g v h s).Funded := by
  apply Upper.Funded.staged
  · exact dispatch_funded g v h s _
  · exact verified_pos _ _ _

end
end FastLDMI.Subcalls
