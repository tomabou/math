import NR15.Tier.WrMono
import NR15.Tier.WrClip
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest.Review
open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Branched Branched.Refill Postorder Postorder.Split Contacts.Remap Observed
variable {F : Type} [Field F] [DecidableEq F] {n m c l k o d i j a b : ℕ}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {y : Refill.File F} {vr : Fast.Ranges} {labels : Mem ℕ} {fees : Mem ℤ}
  {e : Fin m ↪ Fin n} {κ : Replace.Packet F}
variable {α β γ ω : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ}
  {Y : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r₀ : Bool} {x z : Fin n}
variable [NeZero n] [NeZero m]
variable {v : Addresses} {w : Mem Bool} {g : Flip.Board F} {side : Fin n → Bool}
  {J : Matrix (Fin n) (Fin n) F}
variable {r p h : ℕ} {S : Selection r} {V U : Selection p} {book : Layout p S n}
  {τ : Reprice.Task (↥V) m} {w' : Fin p → ℤ} {L : Prices r h} {init : Fin n → ℤ}
  {mates : Mem ℕ}
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}
  {result : Sparse.Stage F} {D : Data F}
open NR15.Small.Screen.Dual.Terminal NR15.Radius
open Branched.Reduce.Peel
local notation "x₀" => problem D j (Data.blocks D j) v
local notation "d₀" => shrink D j (Data.blocks D j) v
set_option maxHeartbeats 1200000

open NR15.Vote

theorem previous_empty (g : Root α c γ b)
    (u : Kept (orderTag n κ).Known r₀ c α π P σ Y A)
    (d : c ≤ o) (t : o < b) (h : x ∈ γ.zone) :
    ¬(orderTag n κ).zone o x := by
  induction u with
  | void => cases g
  | pair | raise => cases g;omega
  | @merge c α β _ _ _ _ _ _ _ u v s a p =>
    cases g with
    | left g => exact a g d
    | right g =>
      by_cases w : o < c+α.nodes
      · exact fun e => Set.disjoint_left.mp s (u.taped.span.inside _ d w _ e) (g.sub h)
      exact p g (le_of_not_gt w)
  | adjust _ _ _ a => exact a g d

namespace Focus
variable (f : Focus D book α J side j γ b v e)
include f

theorem extracted (s : StrictMono e) :
    NR15.Vote.Extract D.file (x₀).file e b := by
  obtain ⟨_,_,_,u,_⟩ := f.ready.kept
  have t : b+γ.nodes ≤ D.file.count := by rw [f.ready.size];simpa using f.root.limits.2
  refine ⟨f.clip,?_,fun o h _ t => f.contains o h t,?_,?_,s,?_⟩
  · intro o h i
    exact previous_empty f.root u (Nat.zero_le o) h (active e f.full.size i)
  · exact (congrArg (b+·) f.count).trans_le t
  · intro i
    exact (f.order.fee D.file.table.2 i).symm
  intro o h
  have z : o < γ.nodes := h.trans_eq f.count
  obtain ⟨x,u,g⟩ := f.ready.tagged.pin f.root (Nat.le_add_right _ o) (Nat.add_lt_add_left z _)
  obtain ⟨i,rfl⟩ := f.full.size.subset u
  exact ⟨i,g⟩

end Focus
end NR53.Repair.Actual.Forest.Review
