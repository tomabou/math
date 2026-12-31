import Rank2.Internal.SeatTape
import Rank2.Reduce.Select

/-!
# Return the restricted trial without an inverse lookup

The recorded address of a real slot is a direct destination. Start
from a zero ambient vector and visit the slots once, writing each
selected value to its destination. The procedure works equally with
many vacant slots, including the empty ambient space.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Layout.Seat
open Internal Large Large.Flow
variable {m q n k : ℕ} {K : Type} [Field K] [DecidableEq K]
  {s : Layout m q} {i : Fin m} {j : Fin q} {S : Area m} {g : Gauge K}
  {W : Wire} {x : W K}

variable {z : Fin q → K} {h : ℕ}

def extract (s : Layout m q) (z : Fin q → K) (l : List (Fin q)) (i : Fin m) : K :=
  if ∃ j ∈ l, s.slot j = some i then s.lift z i else 0

omit [DecidableEq K] in
theorem extract_real (s : Layout m q) (z : Fin q → K) (l : List (Fin q))
    (he : s.slot j = some i) :
    extract s z (j::l) = Function.update (extract s z l) i (z j) := by
  funext k
  by_cases hk : k = i
  · subst k
    simp [extract,he,at_eq he]
  rw [Function.update_of_ne hk]
  simp [extract,he,Ne.symm hk]

omit [DecidableEq K] in
theorem extract_void (s : Layout m q) (z : Fin q → K) (l : List (Fin q))
    (he : s.slot j = none) : extract s z (j::l) = extract s z l := by
  funext k
  simp [extract,he]

omit [DecidableEq K] in
theorem extract_full (s : Layout m q) (z : Fin q → K) :
    extract s z (List.finRange q) = s.lift z := by
  funext i
  by_cases hi : i ∈ s.area
  · obtain ⟨j,hj⟩ := mem.mp hi
    exact ite_eq_left ⟨j,List.mem_finRange _,hj⟩
  have hz : s.lift z i = 0 := not_not.mp fun h => hi (s.out _ _ h)
  simp [extract,hz]

def scatterList (s : Layout m q) : List (Fin q) → Code (Point q) (Point m)
  | [] => .tab fun _ => .lit false
  | j::l =>
    let v := scatterList s l
    .cond (.le (.number (tag (s.slot j))) (.number 0)) v
      (match s.slot j with
       | none => v
       | some i => .write v (.addr i) (.atIdx .arg j))

theorem scatterList_ok (s : Layout m q) (l : List (Fin q))
    (hh : 2 ≤ h) (hz : Stage.Bounded g h z) :
    Cost g (scatterList s l) z (extract s z l) (m*3+8*l.length) h := by
  induction l with
  | nil =>
    have he : extract s z [] = fun _ => 0 := by funext i;simp [extract]
    have hv := Cost.table fun _ : Fin m => Cost.lit g (A:=Point q) z false
    rw [Fintype.card_fin] at hv
    rw [he]
    exact hv.weaken (by simp) hh
  | cons j l ih =>
    have hb := (Cost.number g (A:=Point q) z (tag (s.slot j))).le (Cost.number g _ 0)
    rw [scatterList,List.length_cons]
    cases he : s.slot j with
    | none =>
      rw [he] at hb
      rw [extract_void s z l he]
      exact (hb.pos (by simp [tag]) ih).weaken (by omega) (by omega)
    | some i =>
      rw [he] at hb
      rw [extract_real s z l he]
      have ht := (Cost.arg (A:=Point q) (g:=g) (h:=h) (x:=z) hz).get j
      exact (hb.neg (by simp [tag]) (ih.set (Cost.addr _ _ i) ht)).weaken
        (by omega) (by omega)

def scatter (s : Layout m q) := scatterList s (List.finRange q)

theorem scatter_ok (s : Layout m q) (hh : 2 ≤ h) (hz : Stage.Bounded g h z) :
    Cost g (scatter s) z (s.lift z) (m*3+8*q) h := by
  have ht := scatterList_ok s (List.finRange q) hh hz
  rw [extract_full,List.length_finRange] at ht
  exact ht

end Rank2.Local.Layout.Seat
