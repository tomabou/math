import NR15.Run.Bill
import NR53.BranchAccess
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bisect

open NR53 NR53.Branch NR15.Run
open scoped Classical
variable {F X Y : Type} [Field F] [DecidableEq F] {b : X → Bool} {fst : X → X}
 {p : Row X Y} {q : Row (X × Y) X} {r : Row ((X × Y) × Y) Y}
 {x : X} {y y' : Y} {d u : ℕ} {t : ℝ} {ι : Type*} {a : ι → Request X Y}


/-- Two dependent recursive calls. Time and height are only certificates. -/
inductive Tree (b : X → Bool) (fst : X → X) (p : Row X Y) (q : Row (X × Y) X)
    (r : Row ((X × Y) × Y) Y) : Request X Y → Prop
  | leaf {s : Request X Y} (e : b s.arg = true) (h : 1 ≤ s.time)
    (v : p s.arg s.val s.time) : Tree b fst p q r s
  | node {s l u : Request X Y} {w : ℝ} (e : b s.arg = false)
    (h : 1 ≤ w) (a : fst s.arg = l.arg)
    (x : Tree b fst p q r l) (y : Tree b fst p q r u)
    (m : l.height < s.height) (n : u.height < s.height)
    (g : w + (l.time+u.time) ≤ s.time)
    (t : q (s.arg,l.val) u.arg w)
    (v : r ((s.arg,l.val),u.val) s.val w) : Tree b fst p q r s

variable {s : Request X Y}

theorem Tree.base (e : Tree b fst p q r s) (z : b s.arg = true) :
    1 ≤ s.time ∧ p s.arg s.val s.time := by
  cases e with
  | leaf _ w h => exact ⟨w,h⟩
  | node a => simp [z] at a

theorem Tree.opened (e : Tree b fst p q r s) (z : b s.arg ≠ true) :
    ∃ (l u : Request X Y) (w : ℝ), 1 ≤ w ∧ fst s.arg = l.arg ∧
      (Tree b fst p q r l ∧ l.height < s.height) ∧
      (Tree b fst p q r u ∧ u.height < s.height) ∧
      w+(l.time+u.time) ≤ s.time ∧
      q (s.arg,l.val) u.arg w ∧ r ((s.arg,l.val),u.val) s.val w := by
  cases e with
  | leaf h => exact absurd h z
  | node _ h a x y m n g t v => exact ⟨_,_,_,h,a,⟨x,m⟩,⟨y,n⟩,g,t,v⟩


end NR15.Bisect
