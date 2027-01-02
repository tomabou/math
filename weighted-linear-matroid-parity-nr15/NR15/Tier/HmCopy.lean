import NR15.Tier.HlCells
import NR15.Tier.HdSegment
import NR53.TieLabPieceCopy
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Reel
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Filtered NR15.Log NR15.Radius
open Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l b t r a d : ℕ} [NeZero n] [NeZero m]
  {i j : Fin n} {e : Fin m ↪ Fin n} {u v : Fin m} {w : Fin m → F} {x : Fin n → F}
  {A B : Matrix (Fin n) (Fin n) F} {X Y : Matrix (Fin m) (Fin m) F}
  {z g : Log.Book F} {entry : Log.Entry F} {f : Mem ℕ} {U V : Set (Fin n)}
  {κ κ' : Replace.Packet F} {κ₀ : Replace.Packet F} {μ : Fin n → Prop} {ν : Fin m → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

variable {u₀ v₀ : Route F n (Fin n)} {σ₀ : Fin n → Bool} {stops : Set ℕ}
    {δ : ℤ} {G C M N D P₀ Q₀ : Matrix (Fin n) (Fin n) F}
variable {A' B' C' M' N' P' Q' : Matrix (Fin n) (Fin n) F}


theorem Cell.idle (h : Kept (orderTag n κ).Known r₀ b α π P σ T E)
    (s : α.zone = Set.range e) (c : Copies n κ b κ' t α.nodes)
    (d : ∀ i ∈ α.zone, ¬ μ i) (r : ∀ i ∈ α.zone, G i = (1 : Matrix (Fin n) (Fin n) F) i)
    (q : ∀ i j, G i j ≠ 0 → j ∈ α.zone → i ∈ α.zone) :
    Cell e a G (full n κ b α.nodes) (full n κ' t α.nodes)
      (marked κ μ b α.nodes) (marked κ' μ t α.nodes) (Log.blank F,Log.blank F) := by
  have v : marked κ' μ t α.nodes = 1 := by
    apply Filtered.vacant
    rintro k z ⟨i,u,w⟩
    have b' := ((c k z).area i).mp u
    exact d i (h.taped.span.inside _ (Nat.le_add_right _ k) (Nat.add_lt_add_left z _) i b') w
  have f : full n κ' t α.nodes = full n κ b α.nodes := by
    suffices ∀ l ≤ α.nodes, full n κ' t l = full n κ b l from this _ le_rfl
    intro l g
    induction l with
    | zero => rfl
    | succ l ih =>
      have a := ih (Nat.le_of_succ_le g)
      have u : step n κ' (t+l) = step n κ (b+l) := by
        have z : Old.pin n κ' (t+l) = Old.pin n κ (b+l) := by simp [Old.pin,(c l g).pin]
        rw [step,step,Old.delta,Old.delta,z,(c l g).row]
      unfold full at a ⊢
      rw [taken (A:=fun _ => True) trivial,taken (A:=fun _ => True) trivial,a,u]
  rw [f,v,segment_empty h d]
  have w := full_block h
  apply Cell.plain (full_unit h) _ (s ▸ w)
  exact commute_extra w (block_lift r trivial_block q) (Commute.one_right _)

end NR15.Reel
