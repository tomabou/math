import NR53.DuoEmit
import NR53.DuoCheck

/-! The pass on arrays agrees with the fold on logical records, including stacks shorter than six. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Reduce
open Wedge Spin Spin.Fold Replace
variable {F : Type} [Field F] {I : Type*} {n k i o : ℕ}
  {t u : Replace.Packet F} {a b : Slip F (Fin n)} {xs ys : List (Slip F (Fin n))}
open scoped Classical
variable {x y : Item F}
namespace Duo
variable {j r : ℕ} {L : Set (Fin n)} {i₀ j₀ : Fin n}
variable [DecidableEq F] {X : Type}

def pushTwo (n : ℕ) (x : Item F) (t : Replace.Packet F) :=
  if check n x t then emit n t (material x (head t) (cut t 1)) else put n t t.1 x

def tour (n : ℕ) (t : Replace.Packet F) :=
  scan (first n t) (fun k => pushTwo n (fetch t k))

def finish (n : ℕ) (t : Replace.Packet F) := tour n t t.1
def pass (n : ℕ) (t : Replace.Packet F) := finish n (pack n t)

theorem push_two (m : Stack n t xs) (h : Note n x a) :
    Stack n (pushTwo n x t) (spliceTwo a xs) := by
  have p : Stack n (put n t t.1 x) (a::xs) := by
    rw [m.1]
    exact place m.2 h
  cases xs with
  | nil =>
    have y : check n x t = false := by simp [check,m.1]
    rw [pushTwo,y]
    exact p
  | cons b ys =>
    rw [pushTwo,spliceTwo]
    split
    next e =>
      have u := (check_eq h m).mp e
      obtain ⟨y,z⟩ := remove m
      rw [ite_eq_left u,material_ok h y z u.1]
      exact emit_ok m u
    next e =>
      rw [ite_eq_right (mt (check_eq h m).mpr e)]
      exact p

theorem travel (m : Read (orderTag n t) 0 xs) :
    Stack n (tour n t xs.length) (Fold.short xs) := by
  induction xs with
  | nil => exact ⟨rfl,trivial⟩
  | cons a xs ih =>
    rw [Read,Nat.zero_add,has_note] at m
    exact push_two (ih m.2) m.1.2

theorem pass_ok (m : Stack n t xs) : Stack n (pass n t) (Fold.short (fold xs)) := by
  have w := stack m.2 m.1
  rw [pass,finish,w.1]
  exact travel w.2

end Duo
end NR53.Branched.Reduce
