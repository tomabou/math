import NR53.PrefixPrices
import NR53.Cabinet

/-! Access an arbitrary depth with one saved frame, even after repeated shortening and regrowth. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53.Front.Pile
open Finset
variable {F : Type} [Field F] {n q i j a : ℕ} {h k : Pile F}

section
variable {b d e : ℕ}

/-- View immediately below the first d frames counted from the top. -/
def sliceAt (h : Pile F) (d : ℕ) : Pile F :=
  if d = 0 then h else ((h.2.2 (h.2.1-d)).1,h.2.1-d,h.2.2)

def lastPin (h : Pile F) (j d : ℕ) : ℕ :=
  if d = 0 then j else (h.2.2 (h.2.1-d)).2.1

theorem slice_zero (h : Pile F) : sliceAt h 0 = h := by simp [sliceAt]

theorem slice_step (h : Pile F) (d : ℕ) : sliceAt h (d+1) = sliceAt (pop h) d := by
  cases d
  · rw [slice_zero]
    rfl
  simp only [sliceAt,Nat.succ_ne_zero,ite_false,pop,Nat.sub_sub,Nat.add_comm 1]

theorem pin_step (h : Pile F) (j d : ℕ) :
    lastPin h j (d+1) = lastPin (pop h) (top h).2.1 d := by
  cases d
  · rfl
  simp only [lastPin,Nat.succ_ne_zero,ite_false,pop,Nat.sub_sub,Nat.add_comm 1]

theorem slice_height (h : Pile F) (d : ℕ) : (sliceAt h d).2.1 = h.2.1-d := by
  cases d
  · rfl
  rfl

theorem slice_agrees (h : Pile F) (d : ℕ) : sliceAt h d = pop^[d] h := by
  induction d generalizing h with
  | zero => rw [slice_zero];rfl
  | succ d ih => rw [slice_step,ih,Function.iterate_succ_apply]

theorem Same.pin (s : Same h k) (m : d ≤ h.2.1) (j : ℕ) :
    lastPin h j d = lastPin k j d := by
  by_cases e : d = 0
  · simp [lastPin,e]
  rw [lastPin,lastPin,s.cells _ (by omega),s.height]

theorem Sums.slice (s : Sums i h) (d : ℕ) : Sums i (sliceAt h d) := by
  induction d generalizing h with
  | zero => rwa [slice_zero]
  | succ d ih => rw [slice_step];exact ih s.pop

end

/-! Uniform constant-cost retrieval for the exact accumulated change, price and coefficient at any depth. -/
section
open Phys
variable [DecidableEq F] {X : Type} {u : X → Pile F} {r s b : X → ℕ} {m : X → ℤ}

theorem fixed_total (p : Fixed F u) : Fixed F (fun x => total (u x)) :=
  p.fst.inc (prefix_cost p p.snd.fst).fst

theorem fixed_factor (p : Fixed F u) : Fixed F (fun x => factor (u x)) :=
  (prefix_cost p p.snd.fst).snd.snd

theorem fixed_cash (p : Fixed F u) (i : Fixed F r) (j : Fixed F s) (w : Fixed F m) :
    Fixed F (fun x => cash (u x) (r x) (s x) (m x)) := by
  have a := prefix_cost p p.snd.fst
  have g : Fixed F (fun x => adjust (r x) (s x) (u x).1) :=
    Fixed.by_test (i.eq j) (((Fixed.int 0).minus p.fst.asInt).congr (by intro; simp)) p.fst.asInt
  apply ((w.plus g).plus (a.fst.asInt.minus ((Fixed.num 2).scale a.snd.fst.asInt))).congr
  intro x
  simp [cash]

theorem fixed_slice (p : Fixed F u) (c : Fixed F b) :
    Fixed F (fun x => sliceAt (u x) (b x)) := by
  have h := p.snd.fst.dec c
  exact Fixed.by_test (c.eq (.num 0)) p ((p.snd.snd.get h).fst.pair (h.pair p.snd.snd))

theorem fixed_pin (p : Fixed F u) (j : Fixed F s) (c : Fixed F b) :
    Fixed F (fun x => lastPin (u x) (s x) (b x)) :=
  Fixed.by_test (c.eq (.num 0)) j (p.snd.snd.get (p.snd.fst.dec c)).snd.fst

end

end NR53.Front.Pile
