import NR53.Weak

/-! W.3, numerical selection of one of the two colors. This is a
deterministic choice. The degree check for rule 4 is proved by summing
a pointwise inequality, so branching of unbounded degree is allowed. -/
set_option autoImplicit false
namespace NR53
open Finset

structure Sites (v : ℕ) where
  load : Fin v → ℕ
  deg : Fin v → ℕ
  color : Fin v → Bool

namespace Sites
variable {v t : ℕ} {x : Sites v}

structure Reduced (x : Sites v) (t : ℕ) : Prop where
  active : 0 < t
  mass : ∑ i, x.load i = t
  degree : (∑ i, x.deg i) + 2 = 2*v
  positive : 1 < v → ∀ i, 0 < x.deg i
  short : ∀ i, x.deg i ≤ 2 → x.deg i ≤ x.load i
  parity : ∀ i, x.deg i % 2 = x.load i % 2

def excess (x : Sites v) (i : Fin v) : ℕ := x.load i - x.deg i

def balanced (x : Sites v) (i : Fin v) : ℕ :=
  if x.deg i ≤ 2 ∧ x.deg i = x.load i then 1 else 0

def surplus (x : Sites v) (i : Fin v) : ℕ :=
  if x.deg i ≤ 2 ∧ x.deg i < x.load i then 1 else 0

theorem Reduced.vertices (h : x.Reduced t) : 0 < v ∧ v ≤ 2*t := by
  have hx := h.degree
  have m := h.mass
  have hv : 0 < v := by omega
  by_cases l : 1 < v
  · have a (i : Fin v) : 3 ≤ x.deg i + 2*x.load i := by
      have := h.positive l i
      by_cases e : x.deg i ≤ 2
      · have := h.short i e; omega
      · omega
    have s := sum_le_sum (s := univ) (fun i _ => a i)
    rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at s
    omega
  · have := h.active; omega

theorem Reduced.many (h : x.Reduced t) (hv : 1 < v) :
    v+2 ≤ 2*((∑ i, x.balanced i) + ∑ i, x.surplus i) := by
  have a (i : Fin v) : 3 ≤ x.deg i + 2*(x.balanced i + x.surplus i) := by
    have := h.positive hv i
    have := h.short i
    unfold balanced surplus
    split_ifs <;> omega
  have s := sum_le_sum (s := univ) (fun i _ => a i)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at s
  have := h.degree
  omega

theorem Reduced.dense (h : x.Reduced t) :
    t ≤ 2*v-2 + ∑ i, x.excess i := by
  have s := sum_le_sum (s := univ) (fun i _ => show x.load i ≤ x.deg i + x.excess i by
    unfold excess; omega)
  rw [sum_add_distrib] at s
  have := h.mass
  have := h.degree
  omega

def weight (x : Sites v) (f : Fin v → ℕ) (c : Bool) :=
  ∑ i, if x.color i = c then f i else 0

def heavy (x : Sites v) (f : Fin v → ℕ) : Bool :=
  decide (x.weight f false < x.weight f true)

def group (x : Sites v) (f : Fin v → ℕ) : Selection v :=
  univ.filter (fun i => x.color i = x.heavy f ∧ 0 < f i)

@[simp] theorem in_group (x : Sites v) (f : Fin v → ℕ) (i : Fin v) :
    i ∈ x.group f ↔ x.color i = x.heavy f ∧ 0 < f i := by simp [group]

theorem double_group (x : Sites v) (f : Fin v → ℕ) :
    (∑ i, f i) ≤ 2*∑ i ∈ x.group f, f i := by
  have a : (∑ i, f i) = x.weight f false + x.weight f true := by
    unfold weight
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases x.color i <;> simp
  have b : (∑ i ∈ x.group f, f i) = x.weight f (x.heavy f) := by
    rw [group,sum_filter,weight]
    apply sum_congr rfl
    intro i _
    by_cases eq : x.color i = x.heavy f
    · simp only [eq,true_and,ite_true]; split <;> omega
    · simp [eq]
  rw [a,b,heavy]
  by_cases e : x.weight f false < x.weight f true <;> simp [e] <;> omega

def dense (v t : ℕ) := v = 1 ∨ 4*v ≤ t
instance decDense : Decidable (dense v t) := by unfold dense; infer_instance

def special (x : Sites v) (t : ℕ) : Prop := ¬ dense v t ∧ v ≤ 4*∑ i, x.balanced i
instance decSpecial : Decidable (x.special t) := by unfold special; infer_instance

def scores (x : Sites v) (t : ℕ) : Fin v → ℕ :=
  if dense v t then x.excess else if x.special t then x.balanced else x.surplus

def chosen (x : Sites v) (t : ℕ) := x.group (x.scores t)

theorem sameColor {i j : Fin v} (a : i ∈ x.chosen t) (b : j ∈ x.chosen t) :
    x.color i = x.color j :=
  ((in_group _ _ _).mp a).1.trans ((in_group _ _ _).mp b).1.symm

theorem special_nodes (a : x.special t) :
    v ≤ 8*(x.chosen t).card ∧
    ∀ i ∈ x.chosen t, x.deg i ≤ 2 ∧ x.deg i = x.load i := by
  have c : x.chosen t = x.group x.balanced := by simp [chosen,scores,a.1,a]
  rw [c]
  have g (i) (hi : i ∈ x.group x.balanced) :
      x.deg i ≤ 2 ∧ x.deg i = x.load i := by
    have e := ((in_group _ _ _).mp hi).2
    unfold balanced at e
    split at e <;> [assumption; omega]
  refine ⟨?_,g⟩
  have eq : (∑ i ∈ x.group x.balanced, x.balanced i) =
      (x.group x.balanced).card := by
    calc
      _ = ∑ _ ∈ x.group x.balanced, 1 := sum_congr rfl (fun i hi => ite_eq_left (g i hi))
      _ = _ := by simp
  have u := x.double_group x.balanced
  rw [eq] at u
  have := a.2
  omega

end Sites
end NR53
