import GMP.Queries.Posts.Hunt
import GMP.Panels.Cell

/-!
# Projecting a local procedure through the registry

The procedure receives the numerical data and its scalar
arguments. Its outputs are returned through the outer frames,
which retain ownership of the three unrelated stores.
-/

namespace GMP.Queries.Posts

open GMP.Cost GMP.Panels GMP.Panels.Dispatch Classes
open GMP.Structures.Mutations

variable {R Y : Type} {f : System R Y} {n : ℕ} {π : Plan f n}
  {x : Date π} {u : Front (Fin n)} {s : State f} {y : Y}
  {a : ArrayOf R} {φ : Equiv.Perm (Fin n)} {k : ℕ}

abbrev Local (Y X Z : Type) := Routine Bit (Y × X) (Y × Z)
abbrev Reader (f : System R Y) (X Z : Type) := Local (State f) X Z

variable {X Z : Type}

def call (f : System R Y) (p : Local Y X Z) (t : State f × X) : Run (State f × Z) :=
  let q := t.1
  let z := frame p.run ((q.1,q.2.1,q.2.2.1,q.2.2.2.1,q.2.2.2.2.1),q.2.2.2.2.2,t.2)
  let w := z.1.1
  (((w.1,w.2.1,w.2.2.1,w.2.2.2.1,w.2.2.2.2,z.1.2.1),z.1.2.2),z.2)

def port (f : System R Y) (p : Local Y X Z) : Reader f X Z :=
  ⟨call f p,by unfold call; certify_cost [p.checked]⟩

def Reads (p : Local Y X Z) (y : Y) (i : X) (z : Z) (c : ℕ) :=
  (p.run (y,i)).1 = (y,z) ∧ (p.run (y,i)).2 ≤ c

theorem Holds.call (h : Holds x u s y a φ k) {p : Local Y X Z} {i : X} {z : Z} {c : ℕ}
    (r : Reads p y i z c) : Reads (port f p) s i z c := by
  have eq : s.2.2.2.2.2 = y := congrArg (fun z => z.2.2) h.env_eq
  simp only [Reads,port,Posts.call,frame,eq,r.1]
  refine ⟨?_,r.2⟩
  rw [← eq]

def cell (f : System R Y) (p : Commit.Entry Y) : Commit.Entry (State f) :=
  ⟨port f p.full,port f p.plain⟩

noncomputable def Date.funds (x : Date π) (u : Front (Fin n)) : Commit.Funds (State f) :=
  ⟨Good x u,credit x u,π.price⟩

theorem Date.cell {T : Type} (x : Date π) (u : Front (Fin n)) (p : Commit.Entry Y)
    (N : Commit.Names n T) (B : Board T) (d : ℕ) (i j : Commit.Index n)
    (get : ∀ y, x.config y → Reads p.full y (d,Commit.address i,Commit.address j)
      (B.A (N.atFlag i) (N.atFlag j)) π.price) :
    Commit.Reads (Posts.cell f p) (x.funds u) N B d i j := by
  intro s ok
  obtain ⟨_,_,_,h⟩ := Good.unpack ok
  obtain ⟨v,t⟩ := h.call (get _ h.env)
  dsimp only [Posts.cell,funds,Commit.Pays]
  rw [v]
  exact ⟨⟨ok,by simpa [add_comm] using Nat.add_le_add_right t (credit x u s)⟩,rfl⟩

theorem Date.trial (x : Date π) (u : Front (Fin n)) (p : Commit.Entry Y)
    (d : ℕ) (row : Bool) (i j : Commit.Index n) (value : Bit)
    (get : ∀ y, x.config y → Reads p.plain y (d,row,Commit.address i,Commit.address j)
      value (π.price+2)) :
    Commit.TrialTouch (Posts.cell f p) (x.funds u) d row i j value := by
  intro s ok
  obtain ⟨_,_,_,h⟩ := Good.unpack ok
  obtain ⟨v,t⟩ := h.call (get _ h.env)
  dsimp only [Posts.cell,funds,Commit.Pays]
  rw [v]
  exact ⟨⟨ok,by simpa [add_comm] using Nat.add_le_add_right t (credit x u s)⟩,rfl⟩

end GMP.Queries.Posts
