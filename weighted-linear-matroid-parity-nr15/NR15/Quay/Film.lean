import NR15.Shore.Base
import NR15.Bay.Fresh
import NR15.Bay.Mooring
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


abbrev tree := Branched.start a.hub 0

theorem catalog : Catalog (w) a.tree a.board.2.1 := by
  have y : Sorted (w) a.board.2.1 := Sorted.job
    (D:=stageJob (w) (prior (w) a.b.state a.table).1 (prior (w) a.b.state a.table).2)
    (Cove.prior_law a.r.receipt).2.1
  have h : Legal (w) a.board.2.1 := a.lawful
  refine ⟨h.valid y,fun i => ?_⟩
  have p : Crop.Slots (Function.Embedding.refl (Fin (w))) (orderTag (w) a.board.2.1)
      (orderTag (w) a.pack.1.tape) := by
    unfold pack Feed.repaired
    rw [refolded_eq]
    exact a.ready.align.slots
  have v : Cone.Maps (Function.Embedding.refl (Fin (w))) a.board.2.1 a.pack.1.tape :=
    ⟨p,fun _ _ i _ => ⟨i,rfl⟩,h⟩
  have u : a.pack.1.width = w := a.after.1
  refine Eq.trans ?_ (Cedar.played u i).symm
  unfold film
  rw [v.size]
  suffices h₀ : ∀ k ≤ a.board.2.1.1, code a.board.2.1 i.val k = code a.pack.1.tape i.val k from
    h₀ _ le_rfl
  intro k d
  induction k with
  | zero => rfl
  | succ k ih =>
    have r := (Shore.align v).course (show k < a.pack.1.tape.1 from d.trans_eq v.size.symm)
    rw [Nat.zero_add] at r
    have r₀ : i ∈ Old.area (w) a.board.2.1 k ↔ i ∈ Old.area (w) a.pack.1.tape k := r.mem
    by_cases m : i ∈ Old.area (w) a.board.2.1 k
    · rw [at_head m,at_head (r₀.mp m),ih (by omega)]
      have t := r.here (r₀.mp m)
      obtain ⟨_,j,l⟩ := t.1
      exact congrArg (fun h => h :: _) (Prod.ext (j.trans l.symm) t.2)
    rw [Cedar.skipped m,Cedar.skipped (mt r₀.mpr m),ih (by omega)]

end Return
end NR15.Bay
