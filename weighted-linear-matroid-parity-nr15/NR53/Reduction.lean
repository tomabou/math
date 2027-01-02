import NR53.Completion
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! W.1 and the objective comparison at the end of W.10.
All functions here specify the mathematical objectives. -/
set_option autoImplicit false

namespace NR53
open Finset
variable {F : Type} [Field F] {r p : ℕ}

abbrev Orig (r p : ℕ) := (Fin p ⊕ Fin p) ⊕ Fin r

def Choice.keys (B : Choice r p) : Finset (Orig r p) :=
  (B.left.disjSum B.right).disjSum B.links

theorem Full.size {A : Mat F r p} {B : Choice r p} (h : Full A B) :
    B.keys.card = r := by simpa only [Choice.keys,card_disjSum] using h.2

def expense (w : Fin p → ℤ) (W : ℕ) : Orig r p → ℤ :=
  Sum.elim (Sum.elim (fun i => W - w i) (fun i => W - w i)) (fun _ => W)

theorem expense_bounds {w : Fin p → ℤ} {W : ℕ} (h : ∀ j, (w j).natAbs ≤ W)
    (i : Orig r p) : 0 ≤ expense w W i ∧ expense w W i ≤ 2*W := by
  rcases i with (i|i)|i
  · have := h i
    simp only [expense,Sum.elim_inl]
    omega
  · have := h i
    simp only [expense,Sum.elim_inl,Sum.elim_inr]
    omega
  · simp only [expense,Sum.elim_inr]
    omega

def cost {α : Type} (c : α → ℤ) (s : Finset α) : ℤ := ∑ i ∈ s, c i

def Cheapest (A : Mat F r p) (c : Orig r p → ℤ) (B : Choice r p) : Prop :=
  Full A B ∧ ∀ D, Full A D → cost c B.keys ≤ cost c D.keys

theorem cost_formula {A : Mat F r p} {B : Choice r p} (h : Full A B)
    (w : Fin p → ℤ) (W : ℕ) :
    cost (expense w W) B.keys = (r:ℤ)*W - value w B.left - value w B.right := by
  simp only [cost,Choice.keys,sum_disjSum,expense,Sum.elim_inl,Sum.elim_inr,
    sum_sub_distrib,sum_const,nsmul_eq_mul,value]
  have e : (B.left.card : ℤ) + B.right.card + B.links.card = r := by exact_mod_cast h.2
  rw [← e]
  ring

theorem lifted_minimum {A : Mat F r p} {w : Fin p → ℤ} {J : Selection p}
    (h : Optimal A w J) (W : ℕ) :
    ∃ S : Selection r, Cheapest A (expense w W) ⟨J,J,S⟩ ∧
      cost (expense w W) (Choice.mk J J S).keys = (r:ℤ)*W - 2*value w J := by
  obtain ⟨S,hs⟩ := h.1.lift
  refine ⟨S,⟨hs,fun D hd => ?_⟩,?_⟩
  · obtain ⟨l,k⟩ := full_iff.mp hd
    rw [cost_formula hs,cost_formula hd]
    dsimp only
    have := h.2 _ l.free
    have := h.2 _ k.free
    omega
  · rw [cost_formula hs]
    dsimp only
    ring

theorem Cheapest.decode {A : Mat F r p} {w : Fin p → ℤ} {W : ℕ} {B : Choice r p}
    (h : Cheapest A (expense w W) B) :
    Optimal A w B.left ∧ Optimal A w B.right := by
  obtain ⟨l,k⟩ := full_iff.mp h.1
  have compare (J) (hj : Free A J) :
      2 * value w J ≤ value w B.left + value w B.right := by
    obtain ⟨S,hs⟩ := hj.lift
    have hh := h.2 _ hs
    rw [cost_formula h.1,cost_formula hs] at hh
    dsimp only at hh
    omega
  have hl := compare _ l.free
  have hk := compare _ k.free
  constructor
  · exact ⟨l.free,fun J hj => by have := compare J hj; omega⟩
  · exact ⟨k.free,fun J hj => by have := compare J hj; omega⟩

def mark {α : Type} (z : α → Bool) (i : α) : ℤ := if z i then 1 else 0

def workCost {α : Type} (c : α → ℤ) (z : α → Bool) (i : α) : ℤ :=
  4 * c i - 4 * mark z i

def scaled {α : Type} (r : ℕ) (c : α → ℤ) (i : α) : ℤ :=
  ((r:ℤ)+1) * c i

theorem mark_bounds {α : Type} (z : α → Bool) (s : Finset α) :
    0 ≤ cost (mark z) s ∧ cost (mark z) s ≤ s.card := by
  simp only [cost,mark,sum_boole]
  exact ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (card_filter_le _ _)⟩

theorem work_formula {α : Type} (c : α → ℤ) (z : α → Bool) (s : Finset α) :
    cost (workCost c z) s = 4 * cost c s - 4 * cost (mark z) s := by
  simp only [cost,workCost,sum_sub_distrib,mul_sum]

theorem cost_scaled {α : Type} (r : ℕ) (c : α → ℤ) (s : Finset α) :
    cost (scaled r c) s = ((r:ℤ)+1)*cost c s := by
  simp only [cost,scaled,mul_sum]

/-- The mark of each original pair can change its contribution by at most
four. The integral separation is strict even at r=0. -/
theorem round_exact {α : Type} {s t : Finset α} {c : α → ℤ} {z : α → Bool}
    (hs : s.card ≤ r)
    (h : cost (workCost (scaled r c) z) s ≤ cost (workCost (scaled r c) z) t) :
    cost c s ≤ cost c t := by
  rw [work_formula,work_formula,cost_scaled,cost_scaled] at h
  have b := (mark_bounds z s).2
  have d := (mark_bounds z t).1
  by_contra! bad
  have le := Int.mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt bad)
    (show 0 ≤ (r:ℤ)+1 by omega)
  rw [mul_add,mul_one] at le
  omega

theorem Cheapest.unmark {A : Mat F r p} {B : Choice r p} {z : Orig r p → Bool}
    {c : Orig r p → ℤ} (h : Cheapest A (workCost (scaled r c) z) B) :
    Cheapest A c B :=
  ⟨h.1,fun D hd => round_exact h.1.size.le (h.2 D hd)⟩

theorem last_digit {A : Mat F r p} {B : Choice r p} {z : Orig r p → Bool}
    {w : Fin p → ℤ} {W : ℕ}
    (h : Cheapest A (workCost (scaled r (expense w W)) z) B) :
    Optimal A w B.left ∧ Optimal A w B.right :=
  h.unmark.decode

end NR53
