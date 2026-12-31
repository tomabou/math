import Rank2.RightBasis.Collect
import Rank2.RightBasis.Book

/-! Row-major iteration by two counters. Division and remainders
appear only in the specification of the order of visits. -/
set_option autoImplicit false
namespace Rank2.RightBasis
open Run
variable {α : Type} {n p w b : ℕ}

structure Cursor (p t : ℕ) where
  row : ℕ
  column : ℕ
  ok : column < p
  index : t = column + p*row

namespace Cursor
variable {t : ℕ}

def start (h : 0 < p) : Cursor p 0 := ⟨0,0,h,by simp⟩

def move (c : Cursor p t) : Cursor p (t+1) :=
  if h : c.column+1 < p then ⟨c.row,c.column+1,h,by have := c.index;omega⟩
  else ⟨c.row+1,0,lt_of_le_of_lt (Nat.zero_le _) c.ok,by
    rw [Nat.mul_succ];have := c.ok;have := c.index;omega⟩

def cell (c : Cursor p t) (ht : t < n*p) : Cell n p :=
  (⟨c.row,by
    by_contra! hz
    have h₁ := Nat.mul_le_mul_left p hz
    rw [Nat.mul_comm n] at ht
    have := c.index
    omega⟩,⟨c.column,c.ok⟩)

theorem cell_order (c : Cursor p t) (ht : t < n*p) :
    c.cell ht = finProdFinEquiv.symm ⟨t,ht⟩ := by
  apply finProdFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact Fin.ext c.index.symm

end Cursor

def walk (f : Cell n p → Run α) (hp : 0 < p) :
    (t : ℕ) → t ≤ n*p → Run (Cursor p t × Vector α t)
  | 0, _ => .step (Cursor.start hp,#v[]) 4
  | t+1, ht =>
    (walk f hp t (Nat.le_of_succ_le ht)).bind fun u =>
      (f (u.1.cell ht)).bind fun z => .step (u.1.move,u.2.push z) 10

def cells (f : Cell n p → Run α) : Run (Vector α (n*p)) :=
  if hp : 0 < p then
    (walk f hp (n*p) le_rfl).bind fun u => .step u.2 3
  else .step (Vector.cast (by rw [Nat.eq_zero_of_not_pos hp,Nat.mul_zero]) #v[]) 3

theorem walked {f : Cell n p → Run α} {v : Cell n p → α}
    (h : ∀ i, Meets (f i) (v i) w b) (hp : 0 < p) (t : ℕ) (ht : t ≤ n*p) :
    ∃ c, Meets (walk f hp t ht)
      (c,Vector.ofFn (fun i => v (finProdFinEquiv.symm (Fin.castLE ht i))))
      (4+t*(w+10)) b := by
  induction t with
  | zero => exact ⟨Cursor.start hp,rfl,by rw [Nat.zero_mul];exact le_rfl,Nat.zero_le _⟩
  | succ t ih =>
    obtain ⟨c,hc⟩ := ih (Nat.le_of_succ_le ht)
    rw [walk, Vector.ofFn_succ]
    refine ⟨c.move,?_⟩
    have hh := h (c.cell ht)
    rw [c.cell_order ht] at hh
    have hs (u : Vector α t) : Meets
        (Run.step (c.move,u.push (v (finProdFinEquiv.symm ⟨t,ht⟩))) 10)
        (c.move,u.push (v (finProdFinEquiv.symm ⟨t,ht⟩))) 10 b := ⟨rfl,le_rfl,Nat.zero_le _⟩
    have h' : Meets (f (c.cell ht)) (v (finProdFinEquiv.symm ⟨t,ht⟩)) w b := by
      rw [c.cell_order ht]; exact hh
    exact (hc.bind (h'.bind (hs _))).weaken (by rw [Nat.succ_mul]; omega) (by simp)

theorem cells_ok {f : Cell n p → Run α} {v : Cell n p → α}
    (h : ∀ i, Meets (f i) (v i) w b) : Meets (cells f) (Vector.ofFn (v ∘ finProdFinEquiv.symm))
      (7+n*p*(w+10)) b := by
  rw [cells]
  split
  next hp =>
    obtain ⟨c,hc⟩ := walked h hp _ le_rfl
    have hs (u : Vector α (n*p)) : Meets (Run.step u 3) u 3 b := ⟨rfl,le_rfl,Nat.zero_le _⟩
    exact (hc.bind (hs _)).weaken (by omega) (by simp)
  next hp =>
    refine ⟨?_,by simp [Run.step];omega,Nat.zero_le _⟩
    ext i hi
    have hz := Nat.eq_zero_of_not_pos hp
    simp [hz] at hi

end Rank2.RightBasis
