import GMP.Queries.Leaf.Query
import GMP.Queries.Leaf.Cycle
import GMP.Queries.Stack.Status

/-!
# Terminal device for exact individual queries

The final level has no graph approximation. Every state change
unloads the old comparison keys and registers the new keys of
the same records. Selection returns a raw row, not a walk.
-/

namespace GMP.Queries.Leaf

open GMP.Cost GMP.Structures.Mutations Stack Keys.Index
open Keys (Bit)

variable {X U Z Y : Type} {M h c i j : ℕ} {z z' : Z} {t : Keys.Test U Y}
  {p : Template X Z U} {g g' : X → U} {rate : ℕ → ℕ} {P : X → Prop}
  {width : Z → Run (Z × ℕ)} {shift : Z → Run Z} {blank : X}

def reserve (width : Z → Run (Z × ℕ)) (t : Keys.Test U Y) (s : ℕ × Z) : Run (State × Z) :=
  Cost.bind (frame width s) fun w =>
  let r := frame (build t) (w.2.1,w.1,w.2.2)
  ((r.1.2,r.1.1),r.2)

def machine (blank : X) (p : Template X Z U) (t : Keys.Test U Y)
    (width : Z → Run (Z × ℕ)) (shift : Z → Run Z) : Device X State Z Y :=
  ⟨reserve width t,scan blank p t true,scan blank p t false,Stack.both (update p t),ask blank t,
    renew (scan blank p t false) shift (scan blank p t true)⟩

theorem reserve_checked (read : Checked Bit width) (w : Works t rate) :
    Checked Bit (reserve width t) := by certify_cost [w.checkedBuild]

theorem machine_checked (sc : Scalar Bit X) (a : Checked Bit p) (w : Works t rate)
    (wh : Checked Bit width) (sh : Checked Bit shift) (blank : X) :
    CheckedDevice (machine blank p t width shift) :=
  ⟨reserve_checked wh w,scan_checked sc a w _ _,scan_checked sc a w _ _,
   both_checked sc (update_checked a w),ask_checked sc w _,
   renew_checked (scan_checked sc a w _ _) sh (scan_checked sc a w _ _)⟩

def bill (M i c r : ℕ) : Bill :=
  ⟨i+(M+1)*r+1,scanFee c r,scanFee c r,cost c r+22,r+8⟩

def status (M h i c r : ℕ) (t : Keys.Test U Y) (g : X → U) : Status X State :=
  ⟨M,blankState M h t,free (seen M h t g),bill M i c r⟩

theorem prepare (w : Works t rate) (wh : (width z).1 = (z,h)) (wc : (width z).2 ≤ i)
    (M : ℕ) : Prepared (reserve width t) M z (blankState M h t) (i+(M+1)*rate h+1) := by
  simp only [Prepared,reserve,frame,Cost.bind,wh]
  exact ⟨True.intro,(w.initial M h).1,Nat.add_le_add_right
    (Nat.add_le_add wc (w.initial M h).2) _⟩

theorem runs (a : Produces p z g c) (w : Works t rate)
    (wh : (width z).1 = (z,h)) (wc : (width z).2 ≤ i)
    (M : ℕ) (P : X → Prop) :
    Runs (machine blank p t width shift) (status M h i c (rate h) t g) z P :=
  ⟨prepare w wh wc M,install a w _ M h P,purge a w _ M h P,
    both_spec (funded a w M h)⟩

theorem advances (a : Produces p z g c) (a' : Produces p z' g' c) (w : Works t rate)
    (move : (shift z).1 = z') (tm : (shift z).2 ≤ j) (P : X → Prop) (M h i : ℕ) :
    Advances (machine blank p t width shift) (status M h i c (rate h) t g)
      (status M h i c (rate h) t g') z z' P
      (replacement (scanFee c (rate h)) (scanFee c (rate h)) j) :=
  (purge a w _ M h P).renew move tm (install a' w _ M h P)

theorem answers {q : Y} {r : X → Bit} (w : Works t rate)
    (e : Exact t h P g q r) (M i c : ℕ) (z : Z) :
    Stack.Answers (machine blank p t width shift) (status M h i c (rate h) t g) z P q r :=
  query_spec w e _ M z

end GMP.Queries.Leaf
