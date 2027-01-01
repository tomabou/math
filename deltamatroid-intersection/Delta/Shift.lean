module

public import Delta.Pair
public import Delta.Elimination

/-! Column shifts and their propagation. A zero entry imposes no constraint. -/
@[expose] public section

namespace Delta
open Matrix Polynomial Finset
noncomputable section
variable {F I J K E : Type*} [Field F]

def Fits (p : F[X]) (a b : ℕ) := p ≠ 0 → a + p.natDegree ≤ b
def Bound (A : Matrix I J F[X]) (s : I → ℕ) (t : J → ℕ) :=
  ∀ i j, Fits (A i j) (s i) (t j)
def Small (A : Matrix I J F[X]) (d : ℕ) := ∀ i j, (A i j).natDegree ≤ d
def mass [Fintype J] (s : J → ℕ) := ∑ i, s i

variable {p q : F[X]} {a b c k : ℕ}

namespace Fits

theorem zero : Fits (0 : F[X]) a b := fun h => (h rfl).elim

theorem plus (h : Fits p a b) (g : Fits q a b) : Fits (p+q) a b := by
  by_cases hp : p = 0
  · rwa [hp, zero_add]
  by_cases hq : q = 0
  · rwa [hq, add_zero]
  intro _
  have := h hp
  have := g hq
  have := natDegree_add_le p q
  omega

theorem times (h : Fits p a b) (g : Fits q b c) : Fits (p*q) a c := by
  intro hpq
  have he := mul_ne_zero_iff.mp hpq
  rw [natDegree_mul he.1 he.2]
  have := h he.1
  have := g he.2
  omega

theorem sum {f : J → F[X]} (S : Finset J) (h : ∀ i ∈ S, Fits (f i) a b) :
    Fits (∑ i ∈ S, f i) a b := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero
  | @insert i S hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).plus (ih fun j hj => h j (mem_insert_of_mem hj))

theorem erase (h : Fits p a b) : p.natDegree ≤ b := by
  by_cases hp : p = 0
  · simp [hp]
  exact (Nat.le_add_left _ _).trans (h hp)

theorem lower (h : Fits p a b) : Fits p 0 b := fun _ => by simpa using h.erase

theorem translate (h : Fits p a b) (k) : Fits p (a+k) (b+k) := by
  intro hp; have := h hp; omega

end Fits

variable {A B : Matrix I J F[X]} {D : Matrix J K F[X]}
  {s : I → ℕ} {t : J → ℕ} {u : K → ℕ}

theorem Bound.mul [Fintype J] (h : Bound A s t) (g : Bound D t u) : Bound (A*D) s u := by
  intro i j
  rw [Matrix.mul_apply]
  exact Fits.sum _ fun l _ => (h i l).times (g l j)

theorem Bound.add (h : Bound A s t) (g : Bound B s t) : Bound (A+B) s t :=
  fun i j => (h i j).plus (g i j)

theorem Bound.lower (h : Bound A s t) : Bound A 0 t := fun i j => (h i j).lower

theorem Bound.sub {I' J' : Type*} (h : Bound A s t) (i : I' → I) (j : J' → J) :
    Bound (A.submatrix i j) (s ∘ i) (t ∘ j) := fun _ _ => h _ _

theorem Bound.translate (h : Bound A s t) (k : ℕ) :
    Bound A (fun i => s i + k) (fun j => t j + k) := fun i j => (h i j).translate k

theorem Bound.pick {A B : Matrix (Pair E) J F[X]} {s}
    (h : Bound A s t) (g : Bound B s t) (τ : E → Mode) : Bound (pick A B τ) s t := by
  intro i j
  cases he : τ (key i) <;> simp only [Delta.pick, of_apply, he]
  · exact h i j
  · exact g i j
  · exact (h i j).plus (g i j)

theorem Small.mul [Fintype J] (h : Small A a) (g : Small D b) : Small (A*D) (a+b) := by
  intro i j
  rw [Matrix.mul_apply]
  exact natDegree_sum_le_of_forall_le _ _ fun k _ =>
    natDegree_mul_le.trans (Nat.add_le_add (h i k) (g k j))

theorem Small.up (h : Small A a) (he : a ≤ b) : Small A b := fun i j => (h i j).trans he

theorem mass_le [Fintype J] (t : J → ℕ) (j : J) : t j ≤ mass t :=
  single_le_sum (f := t) (fun _ _ => Nat.zero_le _) (mem_univ _)

theorem mass_equiv [Fintype I] [Fintype J] (t : J → ℕ) (f : I ≃ J) :
    mass (t ∘ f) = mass t := Fintype.sum_equiv f _ _ fun _ => rfl

theorem mass_add [Fintype I] (s : I → ℕ) (k : ℕ) :
    mass (fun i => s i + k) = mass s + Fintype.card I * k := by
  simp [mass, sum_add_distrib]

theorem mass_pair [Fintype I] [Fintype J] (s : I → ℕ) (t : J → ℕ) :
    mass (Sum.elim s t) = mass s + mass t := Fintype.sum_sum_type _

end
end Delta
