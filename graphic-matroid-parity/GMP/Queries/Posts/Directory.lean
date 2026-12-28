import GMP.Queries.Posts.Claims
import GMP.Queries.Posts.Start
import GMP.Queries.Posts.Repair

/-!
# Numerical service backed by the comparison hierarchy

A batch is initialized exactly once. The two optional directory
operations, insertion and disposal, have no clients in the panel
driver. All live changes go through the certified operations.
-/

namespace GMP.Queries.Posts

open GMP.Cost GMP.Panels GMP.Panels.Dispatch Classes
open GMP.Structures.Mutations

variable {R Y : Type} {f : System R Y} {n : ℕ} {π : Plan f n}
  {x : Date π} {u : Front (Fin n)} {s : State f} {y : Y}
  {a : ArrayOf R} {φ : Equiv.Perm (Fin n)} {k : ℕ}

abbrev Step (f : System R Y) := Routine Bit (State f × Dispatch.Advance) (State f)

structure Control (f : System R Y) where
  read : Decode R Y
  pair : Local Y Dispatch.Keys (Bool × Bool)
  step : Step f

variable {D : Control f}

def Control.directory (D : Control f) (r : R) (e : Scalar Bit R) : Directory (State f) where
  seek := ⟨seek f r D.read,seek_checked f r D.read e⟩
  erase := ⟨erase f r,erase_checked f r e⟩
  merge := ⟨join f r,join_checked f r e⟩
  insert := ⟨fun z => ret z.1,by certify_cost⟩
  advance := D.step
  dispose := ⟨fun z => ret z.1,by certify_cost⟩

def Control.service (D : Control f) (r : R) (e : Scalar Bit R) : Service (State f) :=
  ⟨D.directory r e,port f D.pair⟩

abbrev Plan.service (π : Plan f n) (D : Control f) := D.service π.r π.scalar

noncomputable def Date.catalog (x : Date π) (D : Control f) :
    Colors.Catalog (π.service D).directory n where
  level := π.level
  valid := Good x
  credit := credit x
  price := π.price
  remove := by
    intro u s h i keep
    obtain ⟨ok,_,pay⟩ := Good.erase h keep (π.level i)
    exact ⟨ok,pay⟩
  combine := by
    intro u s h i j req _
    obtain ⟨ok,_,pay⟩ := Good.join h req (π.level i)
    exact ⟨ok,pay⟩

theorem catalog_funds (x : Date π) (D : Control f) (u : Front (Fin n)) :
    Commit.Funds.mk ((x.catalog D).valid u) ((x.catalog D).credit u)
      (x.catalog D).price = x.funds u := rfl

theorem Ready.seek {q : Request} {v : Fin n → Bit} {P : Claim n}
    (e : Ready x u D.read q v P) (h : Good x u s) :
    let z := (π.service D).directory.seek.run (s,q)
    z.1.1 = s ∧ z.2 ≤ π.price ∧ ∃ w, z.1.2 = w.1 ∧ Result u q v P w := by
  obtain ⟨v,c,ok⟩ := e.run h
  exact ⟨v,c,_,rfl,ok⟩

end GMP.Queries.Posts
