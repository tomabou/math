import FastLDMI.Even.Polynomial

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Even
open Star
noncomputable section

variable {I V K : Type} [Fintype I] [DecidableEq I] [Field K]
    [Fintype V] [DecidableEq V] {A : Mat I K} {S T U : Finset I}
    {x y h i : I} {d t u : Finset V} {p j : V} {l m n : ℕ}

open MvPolynomial
variable {a b z : MvPolynomial V K} {c : K}

open Sum
variable {D : Mat (Axes I V) K} {R : Finset (Axes I V)} {s : Finset V}


abbrev Profile := ℕ → Prop

def flux (p q : Profile) (l : ℕ) := ∃ i j, i+j ≤ l ∧ p i ∧ q j

theorem product (h : a.totalDegree ≤ m) (g : b.totalDegree ≤ m) :
    reaches (m+m) l (a*b) ↔ flux (fun i => reaches m i a) (fun i => reaches m i b) l := by
  by_cases x : a = 0
  · simp [x,reaches,flux]
  by_cases y : b = 0
  · simp [y,reaches,flux]
  simp only [flux,reaches,mul_ne_zero_iff,totalDegree_mul_of_isDomain x y]
  constructor
  · intro e
    exact ⟨m-a.totalDegree,m-b.totalDegree,by omega,⟨x,by omega⟩,y,by omega⟩
  rintro ⟨i,j,w,⟨_,e⟩,_,t⟩
  exact ⟨⟨x,y⟩,by omega⟩

theorem poly.product_iff {T : Finset (Axes I V)} (x : poly D d T a) (y : poly D d R b)
    (e : c ≠ 0) : reaches (d.card+d.card) l (C c*a*b) ↔ flux (low D d T) (low D d R) l := by
  rw [mul_assoc,scale e,product x.2.1 y.2.1]
  simp only [x.2.2,y.2.2]

structure Ring (α β γ : Prop) : Prop where
  left : α → β ∨ γ
  mid : β → γ ∨ α
  right : γ → α ∨ β

theorem triangle (m l : ℕ) (w : a+b+z = 0) :
    Ring (reaches m l a) (reaches m l b) (reaches m l z) := by
  have step (a b z : MvPolynomial V K) (e : a+b+z = 0) :
      reaches m l a → reaches m l b ∨ reaches m l z := by
    intro h
    have x : b+z = -a := eq_neg_of_add_eq_zero_right (by rwa [←add_assoc])
    exact of_add (by simpa [x,reaches] using h)
  exact ⟨step _ _ _ w,step _ _ _ ((by ac_rfl : b+z+a = a+b+z).trans w),
    step _ _ _ ((by ac_rfl : z+a+b = a+b+z).trans w)⟩


end
end FastLDMI.Even
