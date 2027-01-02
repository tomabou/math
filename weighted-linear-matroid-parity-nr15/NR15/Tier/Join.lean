import NR15.Tier.Single

/-!
Lift all solutions of the two recursive calls by a single rectangular
product. The call depth is the logarithm of the padded timeline.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Stream
open NR53 NR53.Skew Matrix Finset
variable {F : Type} [Field F]

def restoreGrid (n t : ℕ) (present : Mem Bool) (p : Mem Bool) (w : Index)
    (Y Z : Grid F) :=
  rectangle n t (fun i j =>
    if decide (i = 0) || (present i && !p i) then
      if j < t / 2 then Y (w.2.2 i) j else Z (w.2.2 i) (j - t / 2)
    else 0)

namespace Board
variable [DecidableEq F] (x : Board F)

def join (Y Z : Grid F) :=
  applyGrid x.n x.t x.lifted (restoreGrid x.n x.t x.present x.selection x.next Y Z)

theorem restored (Y Z : Grid F) (j : ℕ) (hj : j < x.t) :
    (fun i : Fin x.n => restoreGrid x.n x.t x.present x.selection x.next Y Z i.val j) =
      gather F x.old (fun i => if j < x.t / 2 then Y i.val j else Z i.val (j-x.t / 2)) := by
  ext i
  by_cases e : i ∈ Set.range x.old
  · obtain ⟨r,rfl⟩ := e
    rw [gather_tag x.inject,restoreGrid,rectangle_in _ (x.old r).isLt hj]
    have g := x.slot.lower _ r.isLt
    have m : x.carry (x.old r).val = true := g.2.1
    rw [carry,carryMask,tab_in _ _ (x.old r).isLt] at m
    rw [ite_eq_left m,show x.next.2.2 (x.old r).val = r.val from g.2.2]
  · have n : x.carry i.val ≠ true := fun m => e (by
      change i ∈ Set.range (mapSlot x.slot)
      rw [map_range]
      exact (mem_ids _ _).mpr m)
    rw [carry,carryMask,tab_in _ _ i.isLt] at n
    rw [gather_miss e,restoreGrid,rectangle_in _ i.isLt hj,ite_eq_right n]

variable {x}

theorem Valid.join_correct (h : x.Valid) (even : x.t = x.t/2 + x.t/2)
    {Y Z : Grid F} (left : (x.slice 0 (x.t/2)).Correct Y)
    (right : (x.slice (x.t/2) (x.t/2)).Correct Z) : x.Correct (x.join Y Z) := by
  intro j hj
  rw [join,apply_at _ _ _ _ hj.1,h.lift,x.restored _ _ _ hj.1]
  by_cases l : j < x.t / 2
  · have a := x.include_asks (l := 0) l (by simpa using hj)
    have e := (h.rel (by omega) a).line (left j a)
    simpa only [zero_add,LinearMap.comp_apply,mulVecLin_apply,ite_eq_left l] using e
  · have m : j - x.t/2 < x.t/2 := by have := hj.1; omega
    have n : x.t/2 + (j-x.t/2) = j := by omega
    have a := x.include_asks (l := x.t/2) m (by rwa [n])
    have e := (h.rel even.ge a).line (right _ a)
    simpa only [n,LinearMap.comp_apply,mulVecLin_apply,ite_eq_right l] using e

def run : ℕ → Board F → Grid F
  | 0, x => x.single
  | d+1, x => x.join (run d (x.slice 0 (x.t/2))) (run d (x.slice (x.t/2) (x.t/2)))

theorem Valid.correct (h : x.Valid) {d : ℕ} (t : x.t = 2^d) : x.Correct (run d x) := by
  induction d generalizing x with
  | zero => exact h.single_correct (by simpa using t)
  | succ d ih =>
    have half : x.t / 2 = 2^d := by rw [t,pow_succ,Nat.mul_div_cancel _ (by decide)]
    have even : x.t = x.t/2 + x.t/2 := by rw [t,pow_succ]; omega
    exact h.join_correct even (ih (h.half (by omega) even) half) (ih (h.half even.ge even) half)

end Board
end NR15.Tier.Stream
