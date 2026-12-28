import GMP.Queries.Posts.Transition
import GMP.Queries.Posts.Short

/-!
# One advance of either numerical service

Time accounting at the boundaries of the descriptor-writing
loop is exactly the credit used by the probe and edit routines.
-/

namespace GMP.Queries.Posts

open GMP.Cost GMP.Panels GMP.Panels.Dispatch Classes
open GMP.Structures.Mutations

variable {R Y : Type} {f : System R Y} {n : ℕ} {π : Plan f n}
  {x : Date π} {u : Front (Fin n)} {s : State f} {y : Y}
  {a : ArrayOf R} {φ : Equiv.Perm (Fin n)} {k : ℕ}

variable {b : Commit.Book} {p : Commit.Positions (Fin n)} {h cap d : ℕ}
  {r : Writer Y} {x' : Date π} {D : Control f}

variable (t : Transition x x' u r b p h cap)

include t in
theorem Transition.moves (eq : D.step = write f r) :
    Nonempty (Commit.Moves (x.catalog D) (x'.catalog D) u b p h cap) := by
  have run : (π.service D).directory.advance.run = record f r :=
    congrArg Routine.run eq
  refine ⟨Ledger.moves ⟨t.state,fun i => t.cost i+2,t.amount,fun _ => t.start,
    fun _ _ => t.finish,?_⟩⟩
  rw [run]
  exact t.step

include t in
theorem Transition.short (eq : D.step = write f r) :
    Nonempty (Commit.Moves (x.short D h) (x'.short D h) u b p h cap) := by
  obtain ⟨m⟩ := t.moves eq
  exact ⟨⟨m.valid,m.credit,m.fee,m.beginAt,m.endAt,m.step,m.amount⟩⟩

theorem short_price {A : Extras f} {U : OpenAt R} {B : Board (Fin n)} {L : Short.Guide B}
    (proofs : ShortTests x D A U h L) :
    ∃ protocol : Short.Protocol L (x.short D h) (π.tools D A) (Short.inspector (π.service D) (π.tools D A)),
      (protocol.unit+13)*(h+1) ≤ (x.short D h).price :=
  ⟨proofs.rules.protocol,le_rfl⟩

end GMP.Queries.Posts
