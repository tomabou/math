import GMP.Queries.Bridge.Open

/-!
# Reusing the same storage

At closure the immediate child has reverted to a dense prefix.
Purging the current input through the ordinary routing procedure
removes every occurrence of every mark, including those introduced by
a deletion during the purge. No step scans an allocated but idle slot.
-/

namespace GMP.Queries.Bridge

open GMP.Cost GMP.Structures GMP.Structures.Mutations Keys.Index Net
open Keys (Bit)

variable {A B Y : Type} {d k u : ℕ} {C : Config}
  {V : Multiset (Edge A B)} {x : Multiset (Row A)}
  {t : Test d A B Y} {rate : ℕ → ℕ} {s : Ready d A B} {v : Pool.Data A}

def Local (C : Config) (d : ℕ) (t : Test d A B Y) (V : Multiset (Edge A B))
    (s : Ready d A B) (x : Multiset (Row A)) :=
  Live C d t V 0 (free (Pool.Valid (C.capacity d))) s x 0

theorem localize (a : Live C d t V u (free (Pool.Valid (C.capacity d))) s x k) :
    Local C d t V s x := by
  obtain ⟨f,b,j,sub,rfl,h,_⟩ := a
  exact ⟨_,_,0,sub,rfl,h,by simp⟩

theorem Local.empty (a : Local C d t V s 0) :
    Empty C d t s := by
  obtain ⟨f,b,j,_,e,h,_⟩ := a
  have g := congrArg Multiset.card e
  rw [input_card,Multiset.card_zero] at g
  have ef : f = 0 := Multiset.card_eq_zero.mp (by omega)
  have eb : b = 0 := Multiset.card_eq_zero.mp (by omega)
  subst f b
  exact h

theorem local_route (w : Works (viewTest t) rate) (pos : 0 < C.F) (z : A × B)
    (ok : C.Good V) :
    Supports (route d t z Pool.change) (Legal C.M) (Local C d t V)
      (debit d (rate C.h) 21 0) := by
  have h := route_spec w pos z (Pool.change_spec _).funded ok 0
  refine ⟨h.smaller,?_⟩
  intro s x y cmd a l g o
  obtain ⟨i,v,tm⟩ := h.change (k := 0) a l g o
  exact ⟨localize v,by omega⟩

def close (d : ℕ) (t : Test d A B Y) (z : A × B) :=
  Pool.feedTo z.1 (route d t z Pool.change) false

theorem close_checked (a : Scalar Bit A) (e : Scalar Bit B) (w : Works (viewTest t) rate)
    (z : A × B) : Checked Bit (close d t z) :=
  Pool.feedTo_checked a z.1 (route_checked a e w z (Pool.change_checked a)) false

def closeRate (d r : ℕ) := 4+debit d r 21 0+3

theorem close_spec (w : Works (viewTest t) rate) (pos : 0 < C.F) (z : A × B)
    (ok : C.Good V) (a : Live C d t V u (free (Pool.Valid (C.capacity d))) s x k)
    (l : Legal C.M x) (q : Pool.Valid C.M v x) :
    let r := close d t z (v,s)
    r.1.1 = v ∧ Empty C d t r.1.2 ∧ r.2 ≤ 1+x.card*closeRate d (rate C.h) := by
  have r := q.purge l z.1 (local_route w pos z ok) (localize a) l
  exact ⟨r.1,r.2.1.empty,r.2.2⟩

end GMP.Queries.Bridge
