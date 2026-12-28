import GMP.Queries.Classes.Live
import GMP.Panels.Registry
import GMP.Panels.Service
import GMP.Panels.ShortRun

/-!
# Joining the comparison device to the pending-row registry

The active slots, current permutation of the color names, the
array of row descriptions and the update credit refer to the
same run. User requests may temporarily replace the stored query.
-/

namespace GMP.Queries.Posts

open GMP.Cost GMP.Panels GMP.Panels.Dispatch Classes
open Anchor (Item)
open GMP.Structures.Mutations (Funded)

abbrev System (R Y : Type) := Engine R (Request × Y)
abbrev State {R Y : Type} (f : System R Y) := Registry.State (Full f)
abbrev ArrayOf (R : Type) := Array (Duo R)
abbrev Log (V R Y : Type) := Epoch.Protocol V (Item R) (ℕ × Request × Y)

def idle : Request := ((0,0,0),0,false,0)

/-- A fixed implementation and one price for the lifetime of a batch. -/
structure Plan {R Y : Type} (f : System R Y) (n : ℕ) where
  V : Type
  p : Log V R Y
  b : ℕ
  h : ℕ
  B : ℕ
  A : ℕ
  T : ℕ
  σ : Epoch.Supports f p (n*(2*b)) h B A T T
  r : R
  scalar : Scalar Bit R
  level : Fin n → ℕ
  positive : 0 < b/2
  fit : n ≤ 2^(b/2)
  price : ℕ
  priceGe : cost b (A*f.price h)+80 ≤ price
  savings : ℕ
  remaining : ArrayOf R → ℕ

variable {R Y : Type} {f : System R Y} {n : ℕ}

structure Date (π : Plan f n) where
  /-- Work prepaid for future updates of the geometric and numerical data. -/
  reserve : ℕ
  index : π.V
  base : Front (Fin n)
  config : Y → Prop
  labels : ArrayOf R → Prop
  active : ∀ y, config y → π.p.active index (0,idle,y) (fun _ => False)
  bounded : ∀ a, labels a → π.remaining a ≤ n

variable {π : Plan f n}

def watch (f : System R Y) (r : R) := Classes.edit r f.device.update

theorem watch_checked (f : System R Y) (r : R) (s : Scalar Bit R) :
    Checked Bit (watch f r) := edit_checked s f.checks.update r

def Date.model (x : Date π) (y : Y) (a : ArrayOf R) :=
  Active π.σ x.index 0 (idle,y) π.r a

def Plan.debit (π : Plan f n) := cost π.b (π.A*f.price π.h)

theorem Date.funding (x : Date π) {y : Y} (e : x.config y) (a : ArrayOf R) :
    Funded (watch f π.r) (Registry.Legal n) (x.model y a) π.debit :=
  paid (x.active _ e)

structure Holds (x : Date π) (u : Front (Fin n)) (s : State f) (y : Y)
    (a : ArrayOf R) (φ : Equiv.Perm (Fin n)) (k : ℕ) : Prop where
  lower : x.base.Refines u
  env : x.config y
  table : x.labels a
  reg : Registry.Registration (x.model y a) u φ s k

variable {x : Date π} {u : Front (Fin n)} {s : State f} {y : Y}
  {a : ArrayOf R} {φ : Equiv.Perm (Fin n)} {k : ℕ}

theorem Holds.data (d : Holds x u s y a φ k) : s.2.1 = (π.b,a) := d.reg.active.1

theorem Holds.env_eq (d : Holds x u s y a φ k) : s.2.2.2 = (0,idle,y) :=
  d.reg.active.2.1

def spare (π : Plan f n) (s : State f) := π.remaining s.2.1.2

theorem Holds.spare (d : Holds x u s y a φ k) : Posts.spare π s = π.remaining a :=
  congrArg π.remaining (congrArg Prod.snd d.data)

def Good (x : Date π) (u : Front (Fin n)) (s : State f) :=
  ∃ k y a φ, Holds x u s y a φ k

theorem Holds.good (d : Holds x u s y a φ k) : Good x u s := ⟨_,_,_,_,d⟩

theorem Good.bound (d : Good x u s) : spare π s ≤ n := by
  obtain ⟨_,_,_,_,h⟩ := d
  rw [h.spare]
  exact x.bounded _ h.table

end GMP.Queries.Posts
