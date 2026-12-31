import Rank2.Machine
import Mathlib.Tactic.Linarith

/-! A persistent array is a binary tree of handles. A leaf stores one
value, a branch two child handles. The split at each depth is fixed by
the layout. The charge per internal descent includes a comparison,
branch, two child loads and index subtraction. Returning from a store
allocates a fresh node and writes two handles to it, without modifying
any previous version. Untouched subtrees are shared. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Bank

inductive Page (A : Type) : ℕ → Type where
  | leaf (x : Option A) : Page A 0
  | node {d : ℕ} (l r : Page A d) : Page A (d+1)

namespace Page
variable {d : ℕ} {A : Type}

def empty : (d : ℕ) → Run (Page A d)
  | 0 => .pure (.leaf none)
  | d+1 => (empty d).bind fun t => .step (.node t t) 3

def branch (l r : Page A d) (i : ℕ) : Run (Bool × Page A d × Page A d × ℕ) :=
  (Run.step (decide (i < 2^d)) 2).bind fun left =>
  (Run.step l).bind fun x => (Run.step r).bind fun y =>
  (Run.step (i - (if left then 0 else 2^d))).bind fun j =>
  .pure (left,x,y,j)

def get : {d : ℕ} → Page A d → ℕ → Run (Option A)
  | _,.leaf x,_ => .step x
  | _,.node l r,i => (branch l r i).bind fun ⟨b,x,y,j⟩ =>
      if b then get x j else get y j

def set : {d : ℕ} → Page A d → ℕ → A → Run (Page A d)
  | _,.leaf _,_,a => .step (.leaf (some a)) 2
  | _,.node l r,i,a => (branch l r i).bind fun ⟨b,x,y,j⟩ =>
      if b then (set x j a).bind fun z => .step (.node z y) 3
      else (set y j a).bind fun z => .step (.node x z) 3

theorem empty_cost (d : ℕ) :
    (empty (A := A) d).work = 3*d ∧ (empty (A := A) d).peak = 0 := by
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih => simp [empty,Run.step,ih,Nat.mul_succ]

theorem get_cost (x : Page A d) (i : ℕ) :
    (x.get i).work = 5*d+1 ∧ (x.get i).peak = 0 := by
  induction x generalizing i with
  | leaf => exact ⟨rfl,rfl⟩
  | @node d l r hl hr =>
    by_cases hi : i < 2^d <;>
      simp [get,branch,Run.pure,Run.step,hl,hr,hi] <;> omega

theorem set_cost (x : Page A d) (i : ℕ) (a : A) :
    (x.set i a).work = 8*d+2 ∧ (x.set i a).peak = 0 := by
  induction x generalizing i with
  | leaf => exact ⟨rfl,rfl⟩
  | @node d l r hl hr =>
    by_cases hi : i < 2^d <;>
      simp [set,branch,Run.pure,Run.step,hl,hr,hi] <;> omega

theorem get_set (x : Page A d) (i j : ℕ) (a : A) (hi : i < 2^d) (hj : j < 2^d) :
    ((x.set i a).val.get j).val = if j = i then some a else (x.get j).val := by
  induction x generalizing i j with
  | leaf =>
    rw [pow_zero] at hi hj
    have : j = i := by omega
    rw [ite_eq_left this]; rfl
  | @node d l r hl hr =>
    rw [pow_succ] at hi hj
    by_cases u : i < 2^d
    · by_cases v : j < 2^d
      · simpa [get,set,branch,Run.pure,Run.step,u,v] using hl i j u v
      · simp [get,set,branch,Run.pure,Run.step,u,v,show j ≠ i by omega]
    · by_cases v : j < 2^d
      · simp [get,set,branch,Run.pure,Run.step,u,v,show j ≠ i by omega]
      · have he : j-2^d = i-2^d ↔ j = i := by omega
        simpa [get,set,branch,Run.pure,Run.step,u,v,he] using
          hr (i-2^d) (j-2^d) (by omega) (by omega)

end Page
end Rank2.Bank
