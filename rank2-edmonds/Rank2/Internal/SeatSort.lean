import Rank2.Internal.Seat
import Rank2.Internal.Counters
import Rank2.Large.Interface

/-!
# Order of incoming coordinates

The comparison tree takes an arbitrary enumeration of a finite list.
It dispatches on paid integer comparisons and returns the increasing
order. The proof gives the same labels for every enumeration of the set.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Layout.Seat
open Internal Large Large.Flow
variable {m q n k : ℕ} {K : Type} [Field K] [DecidableEq K]
  {s : Layout m q} {i : Fin m} {j : Fin q} {S : Area m} {g : Gauge K}
  {W : Wire} {x : W K}

def place (i : Fin m) : List (Fin m) → Flow W W (List (Fin m))
  | [] => ret [i]
  | j::l => test (.le (.number i.val) (.number j.val))
    (ret (i::j::l)) ((place i l).map (List.cons j))

theorem place_ok (g : Gauge K) (x : W K) (i : Fin m) (l : List (Fin m)) :
    Holds (place i l) (height g) x x (List.orderedInsert (· ≤ ·) i l) (4*l.length) 0 := by
  induction l with
  | nil => exact ret_spec ..
  | cons j l ih =>
    have ht := (Cost.number g x i.val).le (Cost.number g x j.val)
    rw [place,List.orderedInsert,List.length_cons]
    by_cases hi : i ≤ j
    · have hv := ht.flag true (by simp [show i.val ≤ j.val from hi])
      rw [ite_eq_left hi]
      exact (test_yes hv.run (ret_spec ..)).weaken (by omega) le_rfl
    have hv := ht.flag false (by simp [show ¬ i.val ≤ j.val from hi])
    rw [ite_eq_right hi]
    exact (test_no hv.run (ih.map (List.cons j))).weaken (by omega) le_rfl

def order : List (Fin m) → Flow W W (List (Fin m))
  | [] => ret []
  | i::l => (order l).bind (place i)

theorem order_ok (g : Gauge K) (x : W K) (l : List (Fin m)) :
    Holds (order l) (height g) x x (List.insertionSort (· ≤ ·) l) (4*l.length^2) 0 := by
  induction l with
  | nil => exact (ret_spec ..).weaken (by omega) le_rfl
  | cons i l ih =>
    rw [order,List.insertionSort]
    have hp := place_ok g x i (List.insertionSort (· ≤ ·) l)
    rw [(List.perm_insertionSort _ l).length_eq] at hp
    exact (ih.bind hp).weaken (by rw [List.length_cons];ring_nf;omega) le_rfl

theorem sorted (g : Gauge K) (x : W K) (S : Area m) (l : List (Fin m))
    (he : l.Perm S.toList) :
    Holds (order l) (height g) x x (S.sort (· ≤ ·)) (4*S.card^2) 0 := by
  have h : List.insertionSort (· ≤ ·) l = S.sort (· ≤ ·) :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
      (List.pairwise_insertionSort _ _) (S.pairwise_sort _)
      ((List.perm_insertionSort _ l).trans (he.trans (S.sort_perm_toList _).symm))
  simpa only [h,he.length_eq,Finset.length_toList] using order_ok g x l

end Rank2.Local.Layout.Seat
