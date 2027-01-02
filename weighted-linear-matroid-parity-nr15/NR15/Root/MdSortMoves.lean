import NR15.Root.MdSortRows
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Match
open NR15.Compact NR15.Spur NR15.Filtered
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d o i₀ j₀ q c u v : ℕ} [NeZero n]
  {i j : Fin n} {x : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {N H M Q : ℕ} {m : Mem Bool} {Z : List (Fin n)}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ


variable {p : Index} {χ : Fin n → Bool}

def notice (n : ℕ) (p : Index) (d : Replace.Directive) : Replace.Directive :=
  (back p d.1,fun _ => 0,d.2.2.1,d.2.2.2.1,tab false n fun i => d.2.2.2.2 (entry p i))

def data (n : ℕ) (p : Index) (κ : Replace.Packet F) (k : ℕ) : Mem F :=
  tab 0 n fun i => κ.2.2 k (entry p i)

def convert (n : ℕ) (p : Index) (κ : Replace.Packet F) : Replace.Packet F :=
  (κ.1,(n,tab (0,fun _ => 0,0,0,fun _ => false) κ.1 fun k =>
    notice n p (κ.2.1.2 k)),tab (fun _ => 0) κ.1 (data n p κ))

structure Straight (n : ℕ) [NeZero n] (χ : Fin n → Bool) (κ : Replace.Packet F) : Prop where
  ordered : Orderly n κ
  addr : ∀ k < κ.1, (κ.2.1.2 k).1 = (Old.pin n κ k).val
  pivot : ∀ k < κ.1, Old.pin n κ k ∈ Old.area n κ k
  diag : ∀ k < κ.1, Old.delta n κ k (Old.pin n κ k) = 0
  inside : ∀ k < κ.1, ∀ i, Old.delta n κ k i ≠ 0 → i ∈ Old.area n κ k
  color : ∀ k < κ.1, ∀ i, Old.delta n κ k i ≠ 0 → χ i = χ (Old.pin n κ k)

theorem observed (e : k < κ.1) :
    (convert n p κ).2.1.2 k = notice n p (κ.2.1.2 k) :=
  tab_in (0,fun _ => 0,0,0,fun _ => false) (fun k => notice n p (κ.2.1.2 k)) e

namespace Correct
variable (h : Correct n p)
include h
local notation "μ₀" => convert n p κ
local notation "ρ" => h.renumber

theorem zone_eq (e : k < κ.1) (i : Fin n) :
    i ∈ Old.area n (μ₀) k ↔ ρ i ∈ zone k := by
  change (((μ₀).2.1.2 k).2.2.2.2 i.val = true) ↔ _
  rw [observed e]
  change tab false n (fun i => (κ.2.1.2 k).2.2.2.2 (entry p i)) i.val = true ↔ _
  rw [tab_in _ _ i.isLt]
  rfl

theorem pin_eq (e : k < κ.1) (b : (κ.2.1.2 k).1 = (tip k).val) :
    Old.pin n (μ₀) k = (ρ).symm (tip k) := by
  have y : ((μ₀).2.1.2 k).1 = ((ρ).symm (tip k)).val := by
    rw [observed e]
    change back p (κ.2.1.2 k).1 = _
    rw [b]
    rfl
  simp [Old.pin,y]

theorem col_eq (e : k < κ.1) (i : Fin n) :
    (orderTag n (μ₀)).col k i = (Γ).col k (ρ i) := by
  change rectangle κ.1 n (μ₀).2.2 k i.val = rectangle κ.1 n κ.2.2 k (ρ i).val
  rw [rectangle_in _ e i.isLt,rectangle_in _ e (ρ i).isLt]
  change (tab (fun _ => 0) κ.1 (data n p κ) k) i.val = _
  rw [tab_in _ _ e,data,tab_in _ _ i.isLt]
  rfl

theorem delta_eq (e : k < κ.1) (b : (κ.2.1.2 k).1 = (tip k).val) (i : Fin n) :
    Old.delta n (μ₀) k i = Old.delta n κ k (ρ i) := by
  rw [Old.delta,Old.delta,h.pin_eq e b,offset,offset,h.col_eq e]
  simp only [Skew.axis,Skew.axis,Pi.single_apply,Pi.single_apply,Equiv.symm_apply_eq]

theorem step_eq (e : k < κ.1) (b : (κ.2.1.2 k).1 = (tip k).val) :
    Reel.step n (μ₀) k = (Reel.step n κ k).submatrix (ρ) (ρ) := by
  ext i j
  simp only [Reel.step,h.pin_eq e b,changeAt,Matrix.add_apply,one_apply,vecMulVec_apply,
    Pi.single_apply,submatrix_apply,h.delta_eq e b,Equiv.apply_eq_iff_eq,
    Equiv.eq_symm_apply]

theorem series_eq (v : Straight n χ κ) (m : ℕ) (w : m ≤ κ.1) :
    Spur.series (Reel.step n (μ₀)) m =
      (Spur.series (Reel.step n κ) m).submatrix (ρ) (ρ) := by
  induction m with
  | zero =>
    ext i j
    change (1 : Matrix (Fin n) (Fin n) F) i j = (1 : Matrix (Fin n) (Fin n) F) (ρ i) (ρ j)
    simp [one_apply]
  | succ m ih =>
    have q : m < κ.1 := w
    rw [series_step,series_step,ih q.le,h.step_eq q (v.addr _ q),submatrix_mul_equiv]

theorem drive_eq (v : Straight n χ κ) (e : Bool) :
    drive e (Spur.series (Reel.step n (μ₀)) (μ₀).1) =
      (drive e (Spur.series (Reel.step n κ) κ.1)).submatrix (ρ) (ρ) := by
  have q : (μ₀).1 = κ.1 := rfl
  rw [q,h.series_eq v _ le_rfl]
  cases e <;> simp [drive]

theorem move_eq (v : Straight n χ κ) (e : Bool) (K : Matrix (Fin n) (Fin n) F) :
    transport (drive e (Spur.series (Reel.step n (μ₀)) (μ₀).1)) (K.submatrix (ρ) (ρ)) =
      (transport (drive e (Spur.series (Reel.step n κ) κ.1)) K).submatrix (ρ) (ρ) := by
  rw [h.drive_eq v,Repair.transport,Repair.transport,submatrix_mul_equiv,transpose_submatrix,
    submatrix_mul_equiv]

theorem orderly (v : Straight n χ κ) : Orderly n (μ₀) := by
  constructor
  · intro k e i j a
    change k < κ.1 at e
    rw [h.step_eq e (v.addr _ e),Matrix.sub_apply,one_apply,submatrix_apply] at a
    rw [h.zone_eq e,h.zone_eq e]
    apply v.ordered.localAt _ e
    simpa only [Matrix.sub_apply,one_apply,Equiv.apply_eq_iff_eq] using a
  · intro k l e w
    change l < κ.1 at w
    rcases v.ordered.monotone _ _ e w with u|u
    · exact Or.inl (fun i t => (h.zone_eq w i).mpr (u ((h.zone_eq (e.trans w) i).mp t)))
    exact Or.inr (Set.disjoint_left.mpr (fun i a b =>
      Set.disjoint_left.mp u ((h.zone_eq w i).mp a) ((h.zone_eq (e.trans w) i).mp b)))
  intro k e
  change k < κ.1 at e
  rw [h.step_eq e (v.addr _ e),isUnit_submatrix_equiv]
  exact v.ordered.unit k e

theorem sound (v : Straight n χ κ) (b : ∀ i, mask p.1 i.val = χ i) :
    Perch.Sound n (count p.1) (μ₀) := by
  refine ⟨h.orderly v,?_⟩
  intro k e
  change k < κ.1 at e
  have x := v.addr k e
  constructor
  · rw [observed e,h.pin_eq e x]
    change back p (κ.2.1.2 k).1 = _
    rw [x]
    rfl
  · rw [h.pin_eq e x,h.zone_eq e,Equiv.apply_symm_apply]
    exact v.pivot _ e
  · rw [h.pin_eq e x,h.delta_eq e x,Equiv.apply_symm_apply]
    exact v.diag _ e
  · intro i
    rw [h.zone_eq e,h.delta_eq e x]
    exact v.inside _ e _
  intro i t
  rw [h.delta_eq e x] at t
  have a := v.color _ e _ t
  have ay := h.colors ((ρ).symm (tip k))
  rw [Equiv.apply_symm_apply,b] at ay
  rw [← b,h.colors,ay,rowBits,rowBits] at a
  rw [h.pin_eq e x]
  simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp a

theorem stack_eq (i : Fin n) :
    Perch.stack (μ₀) i = Perch.stack κ (ρ i) := by
  ext t
  rw [Perch.in_stack,Perch.in_stack]
  exact and_congr_right (fun e => h.zone_eq (κ:=κ) e i)

end Correct

end NR15.Root.Match
