import GMP.Queries.Classes.Repair
import GMP.Queries.Epoch

/-!
# The active records of a comparison device

The channel lives in a dedicated scalar of the environment. Each
search substitutes its channel there and restores the old scalar
afterwards. Only the current request needs to be in the remaining
part of the environment.
-/

namespace GMP.Queries.Classes

open GMP.Cost GMP.Structures.Mutations Keys.Index
open Anchor (Item)
open Keys (Bit)

abbrev Engine (R Z : Type) := Epoch.Program (Item R) (ℕ × Z)
abbrev Work {R Z : Type} (f : Engine R Z) := Stack.Cell (Item R) f.state × ℕ × Z
abbrev Full {R Z : Type} (f : Engine R Z) := Store R (Work f)

variable {R Z V : Type} {f : Engine R Z} {p : Epoch.Protocol V (Item R) (ℕ × Z)}
  {b n h B A T i : ℕ} {r : R} {a : Array (Duo R)} {z : Z} {u : V}
  {σ : Epoch.Supports f p (n*(2*b)) h B A T T}

def get (f : Engine R Z) : Lookup R (Work f) :=
  fun s =>
  let out := frame f.find (s.1.2.1,s.1.1,s.2,s.1.2.2)
  (((out.1.2.1.1,out.1.1,out.1.2.1.2.2),out.1.2.2),out.2)

def find (f : Engine R Z) (r : R) (x : Full f × ℕ × Ban) : Run (Full f × Maybe R) :=
  Cost.bind (Cost.mul 2 x.1.1.1) fun m =>
  let t := frame (search (get f) r) (x.1.1,x.1.2,m,x.2)
  (((t.1.1,t.1.2.1),t.1.2.2),t.2)

def start (f : Engine R Z) (r : R) (x : (ℕ × InfoTable R) × ℕ × Z) : Run (Full f) :=
  Cost.bind (Cost.mul 2 x.1.2.1) fun m =>
  Cost.bind (Cost.mul x.1.1 m) fun t => frame (f.boot (0,r)) (x.1.2,t,x.2)

def advance (f : Engine R Z) : Full f → Run (Full f) := frame f.device.advance

theorem get_checked (f : Engine R Z) : Checked Bit (get f) := by
  certify_cost [f.find_checked]

theorem find_checked (e : Scalar Bit R) (f : Engine R Z) (r : R) :
    Checked Bit (find f r) := by certify_cost [search_checked e (get_checked f) r]

theorem start_checked (e : Scalar Bit R) (f : Engine R Z) (r : R) :
    Checked Bit (start f r) := by certify_cost [f.boot_checked (.pair .index e) (0,r)]

theorem advance_checked (f : Engine R Z) : Checked Bit (advance f) := .frame f.checks.advance

def Active (σ : Epoch.Supports f p (n*(2*b)) h B A T T) (u : V) (i : ℕ) (z : Z)
    (r : R) (a : Array (Duo R)) :=
  holds r b a (Stack.held (i,z) (σ.bank u))

theorem paid (on : p.active u (i,z) P) :
    Funded (edit r f.device.update) (Legal n) (Active σ u i z r a) (cost b (A*f.price h)) :=
  edit_funded (σ.funded on) r a

def initial (n b B c : ℕ) := 14+14*(n*(2*b))+2*(B*c)

theorem opened (on : p.active u (i,z) P) (zero : p.date u = 0)
    (a : Array (Duo R)) (r : R) :
    let t := start f r ((n,b,a),i,z)
    ∃ k, Active σ u i z r a t.1 0 k ∧ t.2+k ≤ initial n b B (f.price h) := by
  obtain ⟨e,k,v,c⟩ := σ.boot on zero (0,r)
  simp only [start,Cost.bind,frame,Cost.mul]
  refine ⟨k,⟨rfl,e,?_⟩,by unfold initial; omega⟩
  simpa [stock] using v

end GMP.Queries.Classes
