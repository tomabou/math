import NR53.TieLabReviewSave
import NR15.Tier.WoLocal
import NR15.Tier.WnClip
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

namespace Focus
variable (f : Focus D book α J side j γ b v e)
include f

theorem contains (k : ℕ) (l : k < (x₀).file.count) :
    zone n D.file.tape (b+k) ⊆ Set.range e := by
  obtain ⟨_,_,_,u,_⟩ := f.ready.kept
  obtain ⟨_,_,q⟩ := f.root.tape u
  have p : k < γ.nodes := l.trans_eq f.count
  exact fun i h => f.full.size.subset
    (q.taped.span.inside _ (Nat.le_add_right _ k) (Nat.add_lt_add_left p _) i h)

theorem region (k : ℕ) (l : k < (x₀).file.count) :
    zone n D.file.tape (b+k) = e '' zone m (x₀).file.tape k := by
  ext i
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := f.contains _ l h
    exact ⟨i,(f.clip.area k l i).mpr h,rfl⟩
  rintro ⟨i,d,rfl⟩
  exact (f.clip.area _ l i).mp d

theorem cropped_wide (a : Wide n D.file.tape) : Wide m (x₀).file.tape := by
  rintro k h ⟨i,j',y⟩
  have t : b+γ.nodes ≤ D.file.count := by rw [f.ready.size];simpa using f.root.limits.2
  apply a (b+k) ((Nat.add_lt_add_left (h.trans_eq f.count) b).trans_le t)
  exact ⟨e i,e j',by rw [f.region k h,y,Set.image_insert_eq,Set.image_singleton]⟩

theorem tinted (a : ∃ bit, NR15.Radius.Uniform side D.file.tape D.runs.1 bit) :
    Tinted m (x₀).file.rows (x₀).file.tape (x₀).spans := by
  obtain ⟨bit,g⟩ := a
  have h : side ∘ e = rowBits m (x₀).file.rows := by
    funext i
    have d := congrFun (f.order.tones f.ready.board) i
    change Branched.signs side (e i) = tones m (x₀).file.rows i at d
    cases v₀ : side (e i) <;> cases v₁ : rowBits m (x₀).file.rows i <;>
      simp [tones,Branched.signs,v₀,v₁] at d ⊢
  unfold Tinted
  rw [← h]
  refine ⟨_,g.clip (b:=j) f.clip f.contains (fun k h => f.valid.index h) ?_⟩
  intro k v o e₀
  have d := f.valid.bounds v e₀.1 e₀.2
  rw [f.lower] at d
  exact ⟨e₀.2.trans_le (f.valid.indexed.partition.upper v),d⟩

end Focus
end NR53.Repair.Actual.Forest.Review
