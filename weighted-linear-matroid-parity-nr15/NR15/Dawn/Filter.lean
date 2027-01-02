import NR15.Dawn.Label

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Dawn

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}


variable (g : Mask r f)
include g

theorem filter_rect (m : Fits r e z) (y : Proper n z) (a : currentPin n z = Wedge.home A)
    (b : Rect z v K) :
    Rect z (focus z (quiet f v) e) (Repair.mask A (onChildren (label r f z) K)) := by
  refine ⟨mask_alt A (onChildren_alt _ b.1),front_color b _ A,?_⟩
  intro i j u
  rw [Middle.focus,m.width,rectangle_in _ u j.isLt]
  have a₀ : (Repair.printed z).2.1 i.val = (Repair.printed z).2.1 j.val ↔ A.ofAxis i = A.ofAxis j := by rw [y i,y j,a,Repair.pin_eq]
  simp only [m.top,Repair.mask,Matrix.of_apply]
  by_cases l : A.ofAxis i = A.ofAxis j
  · rw [ite_eq_left (a₀.mpr l),ite_eq_left l]
  rw [ite_eq_right (mt a₀.mp l),ite_eq_right l]
  by_cases d : label r f z i = label r f z j
  · have w : f i.val = true := by
      by_contra y
      have t := g.off d (Bool.eq_false_iff.mpr y)
      rw [a] at t
      exact l ((home_iff A _ _).mp t)
    rw [ite_eq_left (congrArg Fin.val (same d)),onChildren_same d,quiet,ite_eq_left w,b.2.2 i j u]
  rw [onChildren_diff d]
  split
  next h =>
    have r₀ : f i.val ≠ true := fun t => d (g.pair t (Fin.ext h))
    exact ite_eq_right r₀
  rfl

theorem input (m : Fits r e z) (y : Proper n z) (a : currentPin n z = Wedge.home A)
    (b : Rect z v K) (p : trialRow n z.1 R = x) (h₀ : MonoRow r.side r.phase x)
    (T : ℕ) :
    InputOK (maskedHubs A (onChildren_alt (label r f z) b.1) x)
      (printed (turn z (quiet f v) R T e)) := by
  refine ⟨m.width,m.bound,?_,?_,?_,front_color b _ A,⟨r.phase,?_⟩⟩
  · intro i
    exact (y i).trans (congrArg Fin.val (congrFun a i))
  · intro i j
    exact (filter_rect g m y a b).edge i j
  · intro i
    exact congrFun p i
  change MonoRow (shade n z) r.phase x
  rw [m.side]
  exact h₀

omit g in
theorem subsumed (t : Repair.mask A (onChildren (label r f z) K) i j ≠ 0) :
    Repair.mask A (onChildren r.top K) i j ≠ 0 := by
  have y := onChildren_local _ _ _ _ (mask_support t).2
  simp only [Repair.mask,Matrix.of_apply,onChildren_same (same y),onChildren_same y] at t ⊢
  exact t


end NR15.Dawn
