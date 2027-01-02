import NR15.Quay.Pass
import NR15.Tangent.Retain

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bay



open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Tier NR15.Tier.Market NR15.Cedar Finset
open NR15.Root.High NR15.Flag.Aux.Epoch
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s y : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g j c : ℕ} {o : Root.Output} {grid : Grid F}
open NR15.Pier NR15.Pier.Item NR15.Root.High.Glide
open NR53.Phys.Reader NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR53.Branched.Rescan.Renew NR53.Wedge NR53.Phase
open NR15.Bay NR53.Repair.Actual.Forest NR53.Phys.Uncut
variable {x : Attempt F c} {Y : Type} {a : I → Y} {T : I → ℝ} {E : I → ℕ}
  {X : I → Attempt F c} {A : ∀ i, Return δ k (X i)}
variable {B : I → Mem ℕ} {U : I → ℕ}

open NR15.Boat NR15.Root.High.Logbook
variable {q : Run x} {a : Return δ k x} {key : Mem ℕ} {fare : ℕ}


open NR15.Shore NR15.Tangent
set_option maxHeartbeats 1800000
set_option quotPrecheck false
open NR53.Phys.Bands NR53.Wedge.Spin NR15.Canopy NR53.Branched.Refill
namespace Return
variable (a : Return δ k x)
local notation "w" => wide₁ x


theorem final_root {j : Fin (t₁ x).pairs} {r : Bool}
    (p : 0 < Level.depth a.tree ((layout a.q.z.τ).leg (j,r)).val) :
    bottom a.tree ((layout a.q.z.τ).leg (j,r)) = ((layout a.q.z.τ).leg (j,true)).val :=
  a.current.label _ _ a.finalNames j r p

end Return
namespace OriginMap
variable (z : OriginMap a.q) {i : Fin (wide₁ x)}
include z

theorem leg (p : 3 < Level.depth (tree₀ x) (z.e i).val) :
    z.e i ∈ Set.range z.old.leg :=
  (Return.previous x).real _ _ z.id _ p

theorem real (p : 3 < Level.depth (tree₀ x) (z.e i).val) :
    i ∈ a.keepers := by
  obtain ⟨b,d⟩ := z.leg p
  exact ⟨b,z.e.injective ((z.map.leg b).trans d)⟩

theorem base (p : 3 < Level.depth (tree₀ x) (z.e i).val) (y : 0 < Level.depth a.tree i.val)
    (r : leafPrice (wide₀ x) (tree₀ x) (z.e i) = leafPrice (wide₁ x) a.tree i) :
    Sources (tree₀ x) a.tree z.e i := by
  have v := Return.previous x
  refine ⟨?_,r,⟨v.sums _,a.current.sums _⟩,v.depth _,a.current.depth _⟩
  obtain ⟨⟨j,b⟩,rfl⟩ := z.real p
  rw [z.map.leg] at p ⊢
  exact ⟨(layout a.q.z.τ).leg (j,true),
    (v.label _ _ z.id j b ((by decide : 0 < 3).trans p)).trans
      (congrArg Fin.val (z.map.leg _)).symm,
    a.final_root y⟩

end OriginMap
namespace Return

end Return
end NR15.Bay
