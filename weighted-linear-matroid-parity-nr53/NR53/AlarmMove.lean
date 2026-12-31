import NR53.AlarmLeaves

/-! A global time jump is one action on the root, regardless of the length of the jump. A speed assignment acts on one interval. Empty source heaps continue accumulating target progress. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j r s t w c l d : ℕ}
open Tournament
variable {z : Lane} {P Q : Targets} {K : Grid ℕ} {q : ℕ × ℕ}

/-- Avoid physically changing the tree on a redundant one-site update. -/
def redundant (d : ℕ) (z : Lane) (q : ℕ × ℕ) (s : ℕ) :=
  decide (q.1 < 2^d) && decide (q.2 = q.1+1) && decide ((inspect d z q.1).1 = s)

def swing (d : ℕ) (z : Lane) (q : ℕ × ℕ) (s : ℕ) : Lane :=
  ((if redundant d z q s then z.1 else changeAt d z.1 q (change s)),z.2)

def pace (P : Targets) (q : ℕ × ℕ) (s : ℕ) : Targets :=
  fun j => if q.1 ≤ j ∧ j < q.2 then (s,(P j).2) else P j

def elapse (z : Lane) (t : ℕ) : Lane :=
  (Seg.stamp rules z.1 0 (advance t),z.2)

def later (P : Targets) (t : ℕ) : Targets :=
  fun j => ((P j).1,(P j).2+t*(level (P j).1:ℤ))

theorem change_act (x : Atom) : act (change s) x = (x.1,s,x.2.2) := by
  simp [act,change,get]

theorem advance_act (x : Atom) :
    act (advance t) x = (x.1,x.2.1,x.2.2+t*(level x.2.1:ℤ)) := by
  simp only [act,advance,Bool.false_eq_true,↓reduceIte,level,get]
  split_ifs <;> simp
  ring

theorem Tracks.swing (e : Tracks n d P K z) :
    Tracks n d (pace P q s) K (Alarm.swing d z q s) := by
  by_cases p : redundant d z q s = true
  · have a : pace P q s = P := by
      simp only [redundant,Bool.and_eq_true,decide_eq_true_eq] at p
      rw [e.inspect p.1.1] at p
      funext j
      rw [pace]
      split
      next h =>
        have g : j = q.1 := by omega
        rw [g,← p.2]
      rfl
    rw [Alarm.swing,ite_eq_left p,a]
    exact e
  rw [Alarm.swing,ite_eq_right p]
  refine ⟨e.trees,?_⟩
  have l := e.globalTree.write (q:=q) (u:=change s)
  have r : range q (change s) (encode P z.2) = encode (pace P q s) z.2 := by
    funext j
    rw [range_eq,change_act]
    by_cases h : q.1 ≤ j ∧ j < q.2 <;> simp [h,encode,pace]
  rw [r] at l
  exact l

theorem Tracks.elapse (e : Tracks n d P K z) :
    Tracks n d (later P t) K (Alarm.elapse z t) := by
  refine ⟨e.trees,?_⟩
  have l := Seg.Packed.stamp (u:=advance t) e.globalTree
  apply l.congr
  intro j _
  change act (advance t) (encode P z.2 j) = encode (later P t) z.2 j
  rw [advance_act]
  simp only [encode,later]
  congr 2
  abel

theorem later_eq {y b : ℤ} (e : Rate b) (a : P j = (slope b,progress t y)) :
    later P k j = (slope b,progress (t+k) (move y b k)) := by
  rw [progress_eq e,later,a]
  simp only [level_eq (slope_lt e)]

end NR53.Alarm
