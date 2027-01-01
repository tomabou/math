import FastLDMI.Blocking.Centre
import LDMI.Border
import LDMI.Reindex
import LDMI.Support

/-!
A rectangular table represents an alternating matrix with two zero
diagonal blocks. Regularity forces equal cardinalities on the two sides.
A nonzero pivot reduces to a scalar outer product.
-/

namespace FastLDMI.Blocking.Root
open LDMI Finset Sum
open scoped symmDiff

variable {K X Y : Type} [Field K] {Q : Mat X K}

theorem Skew.alt (a : Skew Q) : Alt Q := ⟨a.diag,a.flip⟩

def rect (A : X → Y → K) : Mat (X ⊕ Y) K
  | .inl i,.inr j => A i j
  | .inr j,.inl i => -A i j
  | _,_ => 0

theorem rect_alt (A : X → Y → K) : Alt (rect A) where
  diag := by rintro (_|_) <;> rfl
  skew := by rintro (_|_) (_|_) <;> simp [rect]

def lower (A : X → Y → K) (e : X) (p : Y) (u : X) (j : Y) :=
  A u j - A u p / A e p * A e j

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {S : Finset X} {T : Finset Y} {A : X → Y → K} {e f : X} {p q : Y}

def Square (A : X → Y → K) (S : Finset X) (T : Finset Y) :=
  Reg (rect A) (S.disjSum T)

theorem Square.card (h : Square A S T) : S.card = T.card := by
  obtain ⟨m,t⟩ := Reg.matching h (rect_alt A)
  let sign : X ⊕ Y → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)
  have z : ∑ i ∈ S.disjSum T, sign i = 0 := by
    apply t.toPaired.sum_zero
    intro i hi
    have edge := t.edge hi
    generalize m i = j at *
    cases i <;> cases j <;> simp [Edge,rect,sign] at *
  simp [sum_disjSum,sign] at z
  omega

theorem square_one : Square A {e} {p} ↔ A e p ≠ 0 := by
  have eq : ({e} : Finset X).disjSum {p} = {inl e,inr p} := by
    ext x; cases x <;> simp
  rw [Square,eq,reg_two (rect_alt A)]
  rfl

/-- The residual restricted to untouched vertices characterises the
regularity of every extension. -/
theorem pivot_cut {B : Mat X K} (a : Alt Q) (nz : Q e f ≠ 0)
    (he : e ∉ S) (hf : f ∉ S)
    (eq : ∀ i ∈ S, ∀ j ∈ S, B i j =
      Q i j + (Q f i * Q e j - Q e i * Q f j) / Q e f) :
    Reg Q (insert e (insert f S)) ↔ Reg B S := by
  have sep : Disjoint ({e,f} : Finset X) S := by simp [he,hf]
  have t := (pivot_correct a nz).reg a (a.pivot _ _) S
  rw [Finset.symmDiff_eq_union sep,insert_union,singleton_union] at t
  refine t.symm.trans (reg_congr ?_)
  intro i hi j hj
  have ne {z x} (hz : z ∈ S) (hx : x ∉ S) : z ≠ x := by rintro rfl; exact hx hz
  rw [pivot_old a (ne hi he) (ne hi hf) (ne hj he) (ne hj hf),eq i hi j hj]

theorem square_lower (nz : A e p ≠ 0) (he : e ∉ S) (hp : p ∉ T) :
    Square A (insert e S) (insert p T) ↔ Square (lower A e p) S T := by
  have eq : (insert e S).disjSum (insert p T) = insert (inl e) (insert (inr p) (S.disjSum T)) := by
    ext x; cases x <;> simp
  rw [Square,eq,Square]
  refine pivot_cut (rect_alt A) nz (by simp [he]) (by simp [hp]) ?_
  rintro (_|_) _ (_|_) _ <;> simp only [rect,lower,div_eq_mul_inv] <;> ring

theorem centre_reduce (a : Skew Q) (h : Q e f ≠ 0) (he : e ∉ S) (hf : f ∉ S) :
    Reg Q (insert e (insert f S)) ↔ Reg (reduce Q e f e f) S := by
  refine pivot_cut a.alt h he hf ?_
  intro i _ j _
  apply mul_right_cancel₀ h
  rw [a.row h,add_mul,div_mul_cancel₀ _ h,a.flip f i,a.flip e i]
  ring

end FastLDMI.Blocking.Root
