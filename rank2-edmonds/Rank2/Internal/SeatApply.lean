import Rank2.Online.Address
import Rank2.Internal.SeatTape

/-!
# Charged layout changes

Each update consumes a single coordinate. The mutable view is the
table of natural-number tags. Continuation labels reproduce exactly
the result of the same writes to the same cells. Each request is
processed in increasing order, independent of its input enumeration.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Layout.Seat
open Internal Large Large.Flow
variable {m q n k : ℕ} {K : Type} [Field K] [DecidableEq K]
  {s : Layout m q} {i : Fin m} {j : Fin q} {S : Area m} {g : Gauge K}
  {W : Wire} {x : W K}

def write (s : Layout m q) (i : Fin m) :
    Option (Fin q) → Flow (Tape q) (Tape q) (Layout m q)
  | none => ret s
  | some j => exec (commit i j) (adopt s i j)

theorem write_ok (g : Gauge K) (hi : i ∉ s.area) (u : Option (Fin q)) :
    let v := u.elim s (adopt s i)
    Holds (write s i u) (height g) (tape s) (tape v) v 3 0 := by
  cases u with
  | none => exact (ret_spec ..).weaken (by decide) le_rfl
  | some j => exact exec_spec (commit_ok g hi j).run _

def push (s : Layout m q) (i : Fin m) : Flow (Tape q) (Tape q) (Layout m q) :=
  test (fresh i) ((vacancy (List.finRange q)).bind (write s i)) (ret s)

theorem push_ok (g : Gauge K) (s : Layout m q) (i : Fin m) :
    Holds (push s i) (height g) (tape s) (tape (settle s i)) (settle s i) (19*q+5) 0 := by
  have ht := fresh_ok g s i
  by_cases hi : i ∈ s.area
  · rw [settle,ite_eq_left hi]
    exact (test_no (ht.flag false (by simp [hi])).run (ret_spec ..)).weaken (by omega) le_rfl
  have hh := vacancy_ok g s (List.finRange q)
  rw [List.length_finRange] at hh
  rw [settle,ite_eq_right hi]
  exact (test_yes (ht.flag true (by simp [hi])).run
    (hh.bind (write_ok g hi (first s)))).weaken (by omega) le_rfl

def loop (s : Layout m q) : List (Fin m) → Flow (Tape q) (Tape q) (Layout m q)
  | [] => ret s
  | i::l => (push s i).bind fun s' => loop s' l

theorem loop_ok (g : Gauge K) (s : Layout m q) (l : List (Fin m)) :
    Holds (loop s l) (height g) (tape s) (tape (load s l)) (load s l)
      (l.length*(19*q+5)) 0 := by
  induction l generalizing s with
  | nil => exact (ret_spec ..).weaken (Nat.zero_le _) le_rfl
  | cons i l ih =>
    rw [loop,load,List.length_cons,Nat.succ_mul,add_comm]
    exact (push_ok g s i).bind (ih (settle s i))

def enqueue (s : Layout m q) (S : Area m) : Flow (Tape q) (Tape q) (Layout m q) :=
  (order (Online.ordered S)).bind (loop s)

def time (q n : ℕ) := 4*n^2 + n*(19*q+5)

theorem enqueue_ok (g : Gauge K) (s : Layout m q) (h : S.card ≤ n) :
    Holds (enqueue s S) (height g) (tape s) (tape (fill s S)) (fill s S)
      (time q n) 0 := by
  have hh := sorted g (W:=Tape q) (tape s) S (Online.ordered S) (S.sort_perm_toList _)
  have ht := loop_ok g s (S.sort (· ≤ ·))
  rw [Finset.length_sort] at ht
  exact (hh.bind ht).weaken (by unfold time;gcongr) le_rfl

def placeAll (s : Layout m q) (S : Area m) : Flow W W (Layout m q) :=
  (enqueue s S).runOn (begin s)

def allowance (q : ℕ) := 3*q + time q q

/-- Include the two coordinates per position when comparing roots. -/
def stipend (q : ℕ) := allowance q + 26*q

theorem placeAll_ok (g : Gauge K) (x : W K) (s : Layout m q) (h : S.card ≤ q) :
    Holds (placeAll s S) (height g) x x (fill s S) (allowance q) 0 :=
  (enqueue_ok g s h).runOn (begin_ok g x s).run

end Rank2.Local.Layout.Seat
