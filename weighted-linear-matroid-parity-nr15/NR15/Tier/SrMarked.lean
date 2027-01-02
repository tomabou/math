import NR53.TieLabReviewPaced
import NR15.Run.Compile

/-! A top component is active exactly when at least one leaf price changes.
The test is independent of both the component size and the numerical cap.
All other components can be copied verbatim. -/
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
  {r₀ : Bool} {x z : Fin n} {heads : Mem ℕ} {lit : Mem Bool}
variable [NeZero n]
variable {v : Addresses} {w : Mem Bool} {g : Flip.Board F} {side : Fin n → Bool}
  {J : Matrix (Fin n) (Fin n) F}
variable [NeZero m] {r p h : ℕ} {S : Selection r} {V U : Selection p} {book : Layout p S n}
  {τ : Reprice.Task (↥V) m} {w' : Fin p → ℤ} {L : Prices r h} {init : Fin n → ℤ}
  {mates : Mem ℕ}
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}
  {result : Sparse.Stage F}
variable {D : Data F}

namespace Data

def stay (D : Data F) (j i : ℕ) :=
  !D.mark j i || decide (D.file.table.2 i = D.init i)

def frozen (D : Data F) (j : ℕ) :=
  scan true (fun i u => u && D.stay j i)

def cool (D : Data F) (j : ℕ) := D.frozen j D.width

theorem still : D.frozen j k = true ↔ ∀ i < k,
    D.mark j i = true → D.file.table.2 i = D.init i := by
  induction k with
  | zero => simp [frozen, scan]
  | succ k ih =>
    change (D.frozen j k && D.stay j k) = _ ↔ _
    rw [Bool.and_eq_true,ih,Nat.forall_lt_succ_right]
    cases e : D.mark j k <;> simp [stay,e]

def active (D : Data F) := D.used.filter fun j => D.cool j ≠ true

theorem active_mem : j ∈ D.active ↔ j ∈ D.used ∧ D.cool j ≠ true :=
  mem_filter

end Data

theorem Focus.cold (f : Focus D book α J side j γ b v e)
    (s : D.cool j = true) (x : Fin n) (u : x ∈ γ.zone) : D.old n x = D.start n x := by
  unfold Data.cool at s
  exact Data.still.mp s x.val (f.ready.width ▸ x.isLt) ((f.area x).mp u)

theorem Focus.hot (f : Focus D book α J side j γ b v e)
    (s : D.cool j ≠ true) : ∃ x ∈ γ.zone, D.old n x ≠ D.start n x := by
  by_contra! z
  apply s
  apply Data.still.mpr
  intro i h a
  let x : Fin n := ⟨i,f.ready.width ▸ h⟩
  exact z x ((f.area x).mpr a)

theorem Focus.small (f : Focus D book α J side j γ b v e)
    (s : D.cool j ≠ true) : v.1.2 ≤ D.cap := by
  obtain ⟨x,h,g⟩ := f.hot s
  exact le_of_not_gt (fun a => g (f.unchanged a x h))

theorem Ready.cap (h : Ready D) (s : j ∈ D.active) : D.height j ≤ D.cap := by
  obtain ⟨_,_,_,_,_,_,_,_,_,q⟩ := h
  obtain ⟨a,b⟩ := Data.active_mem.mp s
  obtain ⟨u,v⟩ := Data.live.mp a
  obtain ⟨_,_,_,f⟩ := q.focus u v
  let : NeZero (D.ids j).1.1 := ⟨f.nonempty.ne'⟩
  exact f.small b

end NR53.Repair.Actual.Forest.Review
