import GMP.Depth.Rows

/-! # The two types of a lower query -/

namespace GMP.Queries.Depth

open GMP.Cost GMP.Structures GMP.Tour GMP.Tour.History
open Anchor (Tuple tokens Within Item Cuts)
open Keys (Bit)
open Ranks (Port CutAt)
open GMP.Panels.Dispatch (Request)
open Levels Channels
open Tracks (Badge Pairs Signal Sides Ledger Source Memory span)

variable {n m Q bits d b h L t i j x H : ℕ} {G : Instance (Fin n) (Fin m)}
  {D : Data} {a : Times} {R E V : Type}
  {c : ℕ} {P : Item Badge → Prop} {r : GMP.Panels.Dispatch.Request} {u : Badge} {y : E}
  {l l' : Ledger G} {ids : Array ℕ} {p : Source E} {e : Sides} {B : Frame}
  {f : Badge → Bit} {w : Signal}

open Thresholds (Book Journal level Follows Listed)
open Ranks (RowAt ColAt)
open Ranks.Port (result)
open Schedule (Picture ViewAt Relevant)
open GMP.Structures.Generation (WithState)

variable {q : Feed E} {z : Item Badge} {v : Choice} {u₀ : Row} {v₀ : Pair}
variable {A A' : Calendar G} {C : ℕ}

theorem class_sum (i : ℕ) (u : Tracks.Twins) :
    contacts (tokens 3 (stamp i)) (tokens 4 (ticket u)) =
      Tracks.atClass i u.1 + Tracks.atClass i u.2 := by
  change contacts (tokens 2 (Tracks.tag i) ++ [0,0,0,0])
    (tokens 3 (Tracks.request u) ++ [0,0,0,0,0,0,0,0]) = _
  rw [← Tracks.class_sum]
  have eq (ys : List ℕ) : contacts [0,0,0,0] ys = 0 := by
    change contacts ([0,0]++[0,0]) ys = _
    rw [contacts_left,CharTwo.add_self_eq_zero]
  rw [contacts_left,eq,add_zero]
  simp only [contacts,Tour.query,List.map_append,List.sum_append,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,CharTwo.add_self_eq_zero]

def Represents (T : Cuts) (c L : ℕ) (A : Calendar G) (i : ℕ) (v : Choice)
    (P : Item Badge → Prop) (f : Badge → Bit) :=
  if Classes.family c then
    ∀ x, P (c,x) → f x = Tracks.atClass x.2.1 v.1.1 + Tracks.atClass x.2.1 v.1.2
  else
    Lift T c L (fun x => (tokens 3 (A.rows i x)).map (A.history.pos i))
      ((tokens 4 v.2).map (A.history.pos i)) P f

def Fits (n m L : ℕ) (v : Choice) :=
  v.1.1 < L ∧ v.1.2 < L ∧ Within 4 v.2 (room n m)

def FitsRows (A : Calendar G) (i c : ℕ) (P : Item Badge → Prop) :=
  ∀ u, P (c,u) → Within 3 (A.rows i u) (room n m)

theorem acts {T : Cuts} (yes : Represents T c L A i v P f)
    (on : FitsRows A i c P) (ok : Fits n m L v) :
    Lift T c L ((lower G C H).items A i c)
      (tokens 4 (key A.history i c v)) P f := by
  rw [Represents] at yes
  unfold key
  split
  · next eq =>
    rw [ite_eq_left eq] at yes
    apply Lift.static
    intro j hj
    have same : (lower G C H).items A i c j = tokens 3 (stamp j.2.1) := by
      change tokens 3 (label A.history i (c,j) (A.rows i j)) = _
      simp only [label,ite_eq_left eq]
    rw [same,class_sum]
    exact yes _ hj
  next ne =>
    rw [ite_eq_right ne] at yes
    refine yes.perm ?_ (List.Perm.of_eq (Tracks.apply_valid (d := 4) (y := v.2) ok.2.2))
    intro j hj
    change (tokens 3 (label A.history i (c,j) (A.rows i j))).Perm _
    simp only [label,ite_eq_right ne]
    exact List.Perm.of_eq (Tracks.apply_valid (d := 3) (y := A.rows i j) (on _ hj))

end GMP.Queries.Depth

