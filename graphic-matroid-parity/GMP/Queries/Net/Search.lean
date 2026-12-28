import GMP.Queries.Net.Get
import GMP.Queries.Net.Journal

/-!
# A dynamic digit network with searchable closed walks

The number of layers is fixed independently of input sizes.
Each nonterminal layer keeps its representative registry and
a journal of exactly the changes made to this registry.
At the end the actual walk index answers comparison queries.
-/

namespace GMP.Queries.Net

open GMP.Cost GMP.Structures GMP.Structures.Mutations
open Digit.Dynamic
open Keys (Label)

def Network : ℕ → Type → Type
  | 0, A => Terminal A
  | d+1, A => Stage A (Track A) (Network d (A × A))

def Snapshot : ℕ → Type → Type
  | 0, _ => Unit
  | d+1, A => Multiset (Row A) × Snapshot d (A × A)

def empty : (d : ℕ) → {A : Type} → Snapshot d A
  | 0, _ => ()
  | d+1, _ => (0,empty d)

variable {A Y R B : Type}

def move : (d : ℕ) → {A : Type} → Keys.Test (Label d A) Y →
    Action A (Network d A)
  | 0, _, t => update t
  | d+1, _, t => cascade mark (move d t)

def Valid (M F N h : ℕ) : (d : ℕ) → {A : Type} → Keys.Test (Label d A) Y →
    ℕ → Snapshot d A → Relation A (Network d A)
  | 0, _, t, _, _ => indexed t M h
  | d+1, _, t, j, u => Holds M F j N (Journal M u.1) (Valid M F N h d t (j+1) u.2)

abbrev Seek (S A Y : Type) := S × Y → Run (S × Maybe A)

def below (q : Seek B R Y) (s : Stage A (Track A) B × Y) :
    Run (Stage A (Track A) B × Maybe R) :=
  let z := frame q ((s.1.1,s.1.2.1),s.1.2.2,s.2)
  (((z.1.1.1,z.1.1.2,z.1.2.1),z.1.2.2),z.2)

def seek : (d : ℕ) → {A : Type} → Keys.Test (Label d A) Y → Label d A →
    Seek (Network d A) (Label d A) Y
  | 0, _, t, b => getWalk t b
  | d+1, _, t, b => below (seek d t b)

def rateMove (r : ℕ) : ℕ → ℕ
  | 0 => r+2
  | d+1 => 51+3*6+3*rateMove r d

variable {M N F h d j : ℕ} {rate : ℕ → ℕ}

theorem label_scalar (a : Scalar Keys.Bit A) (d : ℕ) :
    Scalar Keys.Bit (Label d A) := by
  induction d generalizing A with
  | zero => exact a
  | succ d ih => exact ih (.pair a a)

theorem below_checked {q : Seek B R Y} (k : Checked Keys.Bit q) :
    Checked Keys.Bit (below (A := A) q) := by certify_cost

theorem rateMove_poly (h : Poly rate) (d : ℕ) : Poly (fun v => rateMove (rate v) d) := by
  induction d with
  | zero => exact h.add (.const 2)
  | succ d ih => exact (Poly.const (51+3*6)).add ((Poly.const 3).mul ih)

variable {t : Keys.Test (Label d A) Y}

theorem move_checked (a : Scalar Keys.Bit A) (w : Keys.Index.Works (viewTest t) rate) :
    Checked Keys.Bit (move d t) := by
  induction d generalizing A with
  | zero => exact update_checked w a
  | succ d ih => exact cascade_checked a (mark_checked a) (ih (.pair a a) w)

theorem seek_checked (a : Scalar Keys.Bit A) (w : Keys.Index.Works (viewTest t) rate)
    (b : Label d A) : Checked Keys.Bit (seek d t b) := by
  induction d generalizing A with
  | zero => exact get_checked w a b
  | succ d ih => exact below_checked (ih (.pair a a) w b)

theorem move_spec (w : Keys.Index.Works (viewTest t) rate) (pos : 0 < F)
    (f : A → List R) (u : Snapshot d A) :
    Supports (move d t) (Legal M F j N f) (Valid M F N h d t j u) (rateMove (rate h) d) := by
  induction d generalizing A j with
  | zero => exact update_spec w M F j N h f
  | succ d ih =>
    exact cascade_spec pos (mark_spec M F j N f u.1) (ih (j := j+1) w (both f) u.2)

end GMP.Queries.Net
