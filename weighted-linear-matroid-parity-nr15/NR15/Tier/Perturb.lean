import NR15.Tier.Price

/-!
A strict price with pair sums separating the multiplicity vector.
The integers here are proof labels only. The defining recurrence
compares a primary cost first and then compares individual bits.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Exterior
open Active Incidence Finset
variable {I : Type} [DecidableEq I] {k : Label I → ℤ}

def Modular (k : Label I → ℤ) :=
  ∀ (i : I) (x y : Label I), i ∉ x → i ∉ y →
    k x + k (insert i y) = k y + k (insert i x)

def perturb (k : Label I → ℤ) (l : List I) (x : Label I) : ℤ :=
  match l with
  | [] => k x
  | i :: l => 3 * perturb k l x + (bits x i).toNat

theorem perturb_add (h : Modular k) (l : List I) : Modular (perturb k l) := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    intro j x y nx ny
    have e := ih j x y nx ny
    simp only [perturb]
    by_cases t : i = j
    · subst i
      simp [bits,nx,ny]
      omega
    · simp only [bits,mem_insert,t,false_or] at *
      omega

theorem perturb_order (k : Label I → ℤ) (l : List I) {x y : Label I}
    (h : perturb k l x ≤ perturb k l y) : k x ≤ k y := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    apply ih
    simp only [perturb] at h
    cases a : bits x i <;> cases b : bits y i <;> simp [a,b] at h <;> omega

theorem perturb_ties (k : Label I → ℤ) (l : List I) {x y z w : Label I}
    (h : perturb k l x + perturb k l y = perturb k l z + perturb k l w) :
    ∀ i ∈ l, (bits x i).toNat + (bits y i).toNat = (bits z i).toNat + (bits w i).toNat := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have q (u : Label I) : (bits u i).toNat ≤ 1 := by cases bits u i <;> decide
    have qx := q x
    have qy := q y
    have qz := q z
    have qw := q w
    simp only [perturb] at h
    intro j hj
    rcases List.mem_cons.mp hj with rfl|m
    · omega
    · exact ih (by omega) _ m

theorem perturb_price (h : Modular k) (l : List I) (all : ∀ i, i ∈ l) :
    Price (perturb k l) := by
  constructor
  · intro x y e
    apply bits_inj
    funext i
    have u := perturb_ties k l (congrArg (fun z => z + z) e) i (all i)
    cases a : bits x i <;> cases b : bits y i <;> simp_all
  · intro x y z w e i
    exact perturb_ties k l e i (all i)
  · exact perturb_add h l

theorem modular_total (f : I → ℤ) : Modular (fun x => ∑ i ∈ x, f i) := by
  intro i x y hx hy
  dsimp only
  rw [sum_insert hx,sum_insert hy]
  ring

theorem modular_sub (h : Modular k) (t : ℤ) : Modular (fun x => k x - t) := by
  intro i x y hx hy
  dsimp only
  have := h i x y hx hy
  omega

variable [Fintype I]

theorem strict_refinement (h : Modular k) :
    ∃ price, Price price ∧ ∀ x y, price x < price y → k x ≤ k y :=
  ⟨perturb k univ.toList,perturb_price h _ (by simp),
    fun _ _ e => perturb_order _ _ e.le⟩

end NR15.Tier.Exterior
