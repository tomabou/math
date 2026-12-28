import GMP.Queries.Bridge.Split

/-!
# Maintaining an anchored graph and a bypass

An interval receives changes in two ways. At opening or when
a vertex is split, a complete edge record can be inserted or removed.
A later arrival from the parent is forwarded with its original value
only. Both procedures update the very same child state.
-/

namespace GMP.Queries.Bridge

open GMP.Cost GMP.Structures GMP.Structures.Mutations Keys.Index Net
open Keys (Bit Label)
open Digit.Dynamic (original)

variable {A B S Y : Type} {d c k : ℕ}

structure Config where
  M : ℕ
  F : ℕ
  N : ℕ
  h : ℕ

def Config.capacity (C : Config) (d : ℕ) := 2*Marks.capacity C.M d+2*C.M
def Config.Good (C : Config) (v : Multiset (Edge A B)) :=
  Digit.Dynamic.Legal C.M C.F 0 C.N original v

abbrev Data (d : ℕ) (A B S : Type) :=
  Pool.Data (Base A B) × Network d (A × B) × S

abbrev Test (d : ℕ) (A B Y : Type) := Keys.Test (Label d (A × B)) Y

def store (d : ℕ) (t : Test d A B Y) (z : A × B) (p : Handler (Row A) S) :
    Handler (Edge A B) (Data d A B S) :=
  Pool.both (Marks.mutate d t z (marks p))

def pass (p : Handler (Row A) S) : Handler (Row A) (Data d A B S) :=
  fun z =>
    let q := frame (bypass p) ((z.1.1,z.1.2.1),z.1.2.2,z.2)
    ((q.1.1.1,q.1.1.2,q.1.2),q.2)

def Held (C : Config) (d : ℕ) (t : Test d A B Y) (R : Account (Row A) S)
    (b : Multiset (Row A)) : Account (Edge A B) (Data d A B S) :=
  Pool.Buffered C.M (Marks.Bank C.M C.F C.N C.h d t 0
    (fun w u => R w (output u b)))

variable {C : Config} {t : Test d A B Y} {R : Account (Row A) S}
  {p : Handler (Row A) S} {v : Multiset (Edge A B)} {b : Multiset (Row A)}
  {rate : ℕ → ℕ} {s : Data d A B S}

theorem store_checked (a : Scalar Bit A) (e : Scalar Bit B) (w : Works (viewTest t) rate)
    (z : A × B) (hp : Checked Bit p) : Checked Bit (store d t z p) :=
  Pool.both_checked (.pair .index (.pair .index (.pair a e)))
    (Marks.mutate_checked (.pair a e) w z (marks_checked a e hp))

theorem pass_checked (a : Scalar Bit A) (hp : Checked Bit p) :
    Checked Bit (pass (d := d) (B := B) p) := by certify_cost [bypass_checked a hp]

theorem store_spec (w : Works (viewTest t) rate) (pos : 0 < C.F) (z : A × B)
    (h : Funded p (Legal (C.capacity d)) R c) (l : Legal C.M b) :
    Funded (store d t z p) C.Good (Held C d t R b)
      (Marks.cost d (rate C.h) (c+2)+22) :=
  Pool.both_spec Net.smaller (Marks.pipeline original w pos z (marks_spec h l))

theorem pass_spec (h : Funded p (Legal (C.capacity d)) R c)
    (t : Test d A B Y) (v : Multiset (Edge A B)) :
    Funded (pass p) (Legal C.M) (fun s b => Held C d t R b s v) (c+4) := by
  refine ⟨fun e a => a.shrink e,?_⟩
  rintro ⟨f,n,w⟩ x y cmd q ⟨pool,empty,u,l,a,b⟩ i j g
  obtain ⟨new,r,tm⟩ := (bypass_spec h l.legal).change b i j g
  exact ⟨new,⟨pool,empty,u,l,a,r⟩,tm⟩

theorem Held.fetch (a : Held C d t R b s v k) : Pool.Valid C.M s.1 v := a.1

theorem Config.Good.legal (a : C.Good v) : Legal C.M v := Net.smaller a

theorem Config.good_empty (C : Config) : C.Good (0 : Multiset (Edge A B)) :=
  ⟨by simp,by simp⟩

theorem Config.Good.shrink {w : Multiset (Edge A B)} (a : C.Good v) (small : w ≤ v) :
    C.Good w := Digit.Dynamic.Legal.shrink a small

end GMP.Queries.Bridge
