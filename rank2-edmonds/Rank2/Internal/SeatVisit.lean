import Rank2.Online.Address
import Rank2.Internal.SeatPositions

/-! Supply the initial and terminal checks with a charged list of
all occupied local coordinates. The result also retains the local
slot address for each such coordinate. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Layout.Seat
open Internal Large Large.Flow
variable {m q n k : ℕ} {K : Type} [Field K] [DecidableEq K]
  {s : Layout m q} {i : Fin m} {j : Fin q} {S : Area m} {g : Gauge K}
  {W : Wire} {x : W K}

def useSlot (s : Layout m q) (i : Line q) (u : List (Position s)) :=
  if h : (s.slot i.1).isSome then ⟨i,h⟩ :: u else u

def visit (s : Layout m q) : List (Line q) → Flow W W (List (Position s))
  | [] => ret []
  | i::l =>
    let t := visit s l
    test (.le (.number 1) (.number (tag (s.slot i.1)))) (t.map (useSlot s i)) t

theorem visit_ok (g : Gauge K) (x : W K) (s : Layout m q) (l : List (Line q)) :
    Holds (visit s l) (height g) x x (occupied s l) (4*l.length) 0 := by
  induction l with
  | nil => exact ret_spec ..
  | cons i l ih =>
    have ht := (Cost.number g x 1).le (Cost.number g x (tag (s.slot i.1)))
    rw [visit,List.length_cons]
    cases he : s.slot i.1 with
    | none =>
      rw [he] at ht
      have hc := (ht.flag false (by simp [tag])).run
      simp only [occupied,he,Option.isSome_none,Bool.false_eq_true,dite_false]
      exact (test_no hc ih).weaken (by omega) le_rfl
    | some j =>
      rw [he] at ht
      have hc := (ht.flag true (by simp [tag])).run
      exact (test_yes hc (ih.map (useSlot s i))).weaken (by omega) le_rfl

def list (s : Layout m q) : Flow W W (List (Position s)) := visit s (Online.ordered Finset.univ)

theorem list_ok (g : Gauge K) (x : W K) (s : Layout m q) :
    Holds (list s) (height g) x x (positions s) (8*q) 0 := by
  exact (visit_ok g x s (Online.ordered Finset.univ)).weaken (by simp [Line];omega) le_rfl

end Rank2.Local.Layout.Seat
