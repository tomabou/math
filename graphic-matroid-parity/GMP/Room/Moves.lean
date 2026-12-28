import GMP.Panels.Service
import GMP.Panels.Shift

/-!
# Preserving a separate workspace beside the row registry

The extra state contains the decoder and the current three slots.
Only a scalar entry request may change those slots. Every registry
operation is the original program performed on a substate.
-/

namespace GMP.Room

open GMP.Cost GMP.Panels GMP.Panels.Dispatch GMP.Panels.Colors

variable {S T U V : Type} {n m h : ℕ} {D : Service S} {q : Directory S}
  {B : Board (Fin n)} {C C' : Catalog q n} {x : Front (Fin n)}
  {i j : Fin n} {a : S} {s : T} {t : U}

def send (T : Type) (k : Routine Bit (S × U) S) : Routine Bit ((T × S) × U) (T × S) :=
  ⟨fun y => frame k.run (y.1.1,y.1.2,y.2),by certify_cost [k.checked]⟩

def ask (T : Type) (k : Routine Bit (S × U) (S × V)) :
    Routine Bit ((T × S) × U) ((T × S) × V) :=
  ⟨fun y =>
    let z := frame k.run (y.1.1,y.1.2,y.2)
    (((z.1.1,z.1.2.1),z.1.2.2),z.2),by certify_cost [k.checked]⟩

def directory (T : Type) (q : Directory S) : Directory (T × S) :=
  ⟨ask T q.seek,send T q.erase,send T q.merge,send T q.insert,send T q.advance,send T q.dispose⟩

def service (T : Type) (D : Service S) : Service (T × S) :=
  ⟨directory T D.directory,ask T D.classify⟩

def book (P : T → Prop) (C : Catalog q n) : Catalog (directory T q) n where
  level := C.level
  valid u y := P y.1 ∧ C.valid u y.2
  credit u y := C.credit u y.2
  price := C.price
  remove := by
    intro u y ok i kept
    have h := C.remove u y.2 ok.2 i kept
    exact ⟨⟨ok.1,h.1⟩,h.2⟩
  combine := by
    intro u y ok i j req eq
    have h := C.combine u y.2 ok.2 i j req eq
    exact ⟨⟨ok.1,h.1⟩,h.2⟩

end GMP.Room

/-!
# The extra state does not change the support tests
-/

namespace GMP.Room

open GMP.Cost GMP.Panels GMP.Panels.Dispatch GMP.Panels.Colors

variable {S T U V : Type} {n m h : ℕ} {D : Service S} {q : Directory S}
  {B : Board (Fin n)} {C C' : Catalog q n} {x : Front (Fin n)}
  {i j : Fin n} {a : S} {s : T} {t : U}

variable {K : Catalog D.directory n} (P : T → Prop)

theorem regular (a : RegularAccess D B x i j K) :
    RegularAccess (service T D) B x i j (book P K) := by
  refine ⟨⟨?_⟩,?_⟩
  · intro y ok v f b
    obtain ⟨new,done⟩ := a.1.correct y.2 ok.2 v f b
    exact ⟨⟨ok.1,new⟩,done⟩
  exact fun y ok v f b => a.2 y.2 ok.2 v f b

theorem limited (a : LimitedAccess D B x i j K) :
    LimitedAccess (service T D) B x i j (book P K) := by
  refine ⟨a.1,a.2.confined,?_,?_⟩
  · intro y ok
    obtain ⟨new,sound,paid⟩ := a.2.inside y.2 ok.2
    exact ⟨⟨ok.1,new⟩,sound,paid⟩
  intro y ok v f b
  obtain ⟨new,sound,paid⟩ := a.2.outside y.2 ok.2 v f b
  exact ⟨⟨ok.1,new⟩,sound,paid⟩

theorem access {z : Bool × Bool} (a : Access D B x i j K z) :
    Access (service T D) B x i j (book P K) z := by
  unfold Access at *
  split_ifs at * <;> first | exact limited P a | exact regular P a

theorem supports (a : Supports D B K) :
    Supports (service T D) B (book P K) := by
  refine ⟨a.levels,?_⟩
  intro u y ok ac i j reach e pos
  obtain ⟨new,read,cost⟩ := a.classify u y.2 ok.2 ac i j reach e pos
  exact ⟨⟨ok.1,new⟩,access P read,cost⟩

end GMP.Room

/-!
# A workspace kept throughout the sequence of pivots
-/

namespace GMP.Room

open GMP.Cost GMP.Panels GMP.Panels.Dispatch GMP.Panels.Colors

variable {S T U V : Type} {n m h : ℕ} {D : Service S} {q : Directory S}
  {B : Board (Fin n)} {C C' : Catalog q n} {x : Front (Fin n)}
  {i j : Fin n} {a : S} {s : T} {t : U}

variable {b : Commit.Book} {z : Commit.Positions (Fin n)} {d : ℕ}

def moves (P : T → Prop) (step : Commit.Moves C C' x b z h d) :
    Commit.Moves (book P C) (book P C') x b z h d where
  valid t u := P u.1 ∧ step.valid t u.2
  credit t u := step.credit t u.2
  fee := step.fee
  beginAt := by
    intro y ok
    have a := step.beginAt y.2 ok.2
    exact ⟨⟨ok.1,a.1⟩,a.2⟩
  endAt := by
    intro y ok
    have a := step.endAt y.2 ok.2
    exact ⟨⟨ok.1,a.1⟩,a.2⟩
  step := by
    intro d lim y ok
    have a := step.step d lim y.2 ok.2
    exact ⟨⟨ok.1,a.1⟩,a.2⟩
  amount := step.amount

end GMP.Room
