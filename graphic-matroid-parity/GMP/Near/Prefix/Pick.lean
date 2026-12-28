import GMP.Near.Prefix.Atoms

/-!
# Excluding one color using at most two witnesses
-/

namespace GMP.Near.Prefix

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

variable {E : Type}

def pick (p : Palette E) (z : E × ℕ × Pair) :=
  let x := z.2.2.1
  let d := z.2.1
  if x = 0 then 0
  else if d = 0 then x
  else if p.row.value (z.1,x) = p.ref.value (z.1,d) then z.2.2.2 else x

def pickFormula (p : Palette E) : Formula Bit (pick p) := by
  fixed_formula [p.row.formula,p.ref.formula]

def Excluding (W : World E) (key : ℕ → ℕ) (j d i : ℕ) :=
  W.member j i ∧ (d = 0 ∨ W.color i ≠ key d)

variable {W : World E} {p : Palette E} {e : E} {n d j : ℕ} {key : ℕ → ℕ}
    {a : Pair}

theorem Colors.pick_mono (h : Colors p W n key) (ok : W.valid e) (hd : d ≤ n)
    (lt : j < W.count) {x : ℕ} (first : W.member j x)
    (mono : ∀ i, W.member j i → W.color i = W.color x) :
    Union.Result (Excluding W key j d) (pick p (e,d,x+1,0)) := by
  by_cases zero : d = 0
  · simp only [pick,Nat.succ_ne_zero,ite_false,ite_eq_left zero,Union.Result,
      Nat.add_sub_cancel]
    exact ⟨first,.inl zero⟩
  have row : p.row.value (e,x+1) = W.color x := h.row e ok x ⟨_,lt,first⟩
  have ref : p.ref.value (e,d) = key d := h.ref e ok d (Nat.pos_of_ne_zero zero) hd
  simp only [pick,Nat.succ_ne_zero,ite_false,ite_eq_right zero,row,ref]
  by_cases eq : W.color x = key d
  · simp only [ite_eq_left eq,Union.Result,ite_true]
    exact fun i m => (m.2.resolve_left zero) ((mono i m.1).trans eq)
  simp only [ite_eq_right eq,Union.Result,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
  exact ⟨first,.inr eq⟩

theorem Colors.pick_two (h : Colors p W n key) (ok : W.valid e) (hd : d ≤ n)
    (lt : j < W.count) {x y : ℕ} (first : W.member j x) (second : W.member j y)
    (diff : W.color x ≠ W.color y) :
    Union.Result (Excluding W key j d) (pick p (e,d,x+1,y+1)) := by
  by_cases zero : d = 0
  · simp only [pick,Nat.succ_ne_zero,ite_false,ite_eq_left zero,Union.Result,
      Nat.add_sub_cancel]
    exact ⟨first,.inl zero⟩
  have row : p.row.value (e,x+1) = W.color x := h.row e ok x ⟨_,lt,first⟩
  have ref : p.ref.value (e,d) = key d := h.ref e ok d (Nat.pos_of_ne_zero zero) hd
  simp only [pick,Nat.succ_ne_zero,ite_false,ite_eq_right zero,row,ref]
  by_cases eq : W.color x = key d
  · simp only [ite_eq_left eq,Union.Result,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    exact ⟨second,.inr (fun same => diff (eq.trans same.symm))⟩
  simp only [ite_eq_right eq,Union.Result,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
  exact ⟨first,.inr eq⟩

theorem Colors.pick_ok (h : Colors p W n key) (ok : W.valid e) (hd : d ≤ n)
    (lt : j < W.count) (answer : Describes W.color (W.member j) a) :
    Union.Result (Excluding W key j d) (pick p (e,d,a)) := by
  cases answer with
  | empty none =>
    simp only [pick,Union.Result,ite_true]
    exact fun i m => none i m.1
  | mono m all => exact h.pick_mono ok hd lt m all
  | two m q diff => exact h.pick_two ok hd lt m q diff

end GMP.Near.Prefix
