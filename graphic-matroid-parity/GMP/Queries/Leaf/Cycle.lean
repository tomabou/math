import GMP.Queries.Leaf.Index
import GMP.Queries.Stack.Pool
import GMP.Queries.Stack.Switch

/-!
# Reloading individual records exactly once per state
-/

namespace GMP.Queries.Leaf

open GMP.Cost GMP.Structures.Mutations Stack Keys.Index
open Keys (Bit)

variable {X U Z Y : Type} {M h c : ℕ} {z : Z} {t : Keys.Test U Y}
  {p : Template X Z U} {g : X → U} {rate : ℕ → ℕ}

def scan (blank : X) (p : Template X Z U) (t : Keys.Test U Y) (b : Bool) :
    Stack.Move (Cell X State) Z :=
  fun s =>
    let r := Pool.feedTo blank (update p t) b (s.1.1,s.1.2,s.2)
    (((r.1.1,r.1.2.1),r.1.2.2),r.2)

theorem scan_checked (sc : Scalar Bit X) (a : Checked Bit p) (w : Works t rate)
    (blank : X) (b : Bool) : Checked Bit (scan blank p t b) := by
  certify_cost [Pool.feedTo_checked sc blank (update_checked a w) b]

def blankState (M h : ℕ) (t : Keys.Test U Y) (s : State) := Stored t M h s 0

def active (M h : ℕ) (t : Keys.Test U Y) (g : X → U) :=
  Pool.Buffered M (free (seen M h t g))

def scanFee (c r : ℕ) : Fee := ⟨1,4+cost c r+3⟩

theorem install (a : Produces p z g c) (w : Works t rate) (blank : X) (M h : ℕ) (P : X → Prop) :
    Transition (scan blank p t true) M z z P (Pool.Buffered M (idle (blankState M h t)))
      (active M h t g) (scanFee c (rate h)) := by
  rintro ⟨pool,s⟩ x k ⟨ok,start⟩ l _
  have nil : seen M h t g s 0 := by rw [seen,Multiset.map_zero]; exact start
  obtain ⟨back,⟨e,new⟩,tm⟩ := ok.install l blank (changes a w M h) (w := (s,z)) ⟨rfl,nil⟩ l
  refine ⟨e,0,⟨?_,new⟩,?_⟩
  · simp only [scan,back]; exact ok
  · exact (Nat.add_zero _).le.trans (tm.trans (Nat.le_add_right _ _))

theorem purge (a : Produces p z g c) (w : Works t rate) (blank : X) (M h : ℕ) (P : X → Prop) :
    Transition (scan blank p t false) M z z P (active M h t g)
      (Pool.Buffered M (idle (blankState M h t))) (scanFee c (rate h)) := by
  rintro ⟨pool,s⟩ x k ⟨ok,start⟩ l _
  obtain ⟨back,⟨e,new⟩,tm⟩ := ok.purge l blank (changes a w M h) (w := (s,z)) ⟨rfl,start⟩ l
  rw [seen,Multiset.map_zero] at new
  refine ⟨e,0,⟨?_,new⟩,?_⟩
  · simp only [scan,back]; exact ok
  · exact (Nat.add_zero _).le.trans (tm.trans (Nat.le_add_right _ _))

end GMP.Queries.Leaf
