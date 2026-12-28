import GMP.Queries.Tracks.Extend

/-!
# Channels for the links between consecutive steps

A missing request contributes threshold zero. At threshold j+1
the two consecutive ranks for a row of class i have odd parity
exactly when i = j. Two thresholds in the same class cancel.
-/

namespace GMP.Queries.Tracks

open GMP.Cost GMP.Structures GMP.Tour GMP.Tour.History
open Anchor (Tuple tokens Within Item)
open Keys (Bit)
open Ranks (Port)
open GMP.Panels.Dispatch (Request)
open Levels

variable {n m Q bits d b h L t i j x : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : ℕ → Bool} {rot : ℕ → ℕ} {D : Data} {a : Times} {R E V : Type}

open Channels

abbrev Badge := ℕ × ℕ × Pairs
abbrev Twins := ℕ × ℕ
abbrev Rays := Pairs × Pairs

def tag (j : ℕ) : Pairs := ((j,j+1),0,0)
def terms (x : Twins) : Pairs := (x,0,0)
def request (x : Twins) : Rays := (terms x,(0,0),0,0)

def atClass (i j : ℕ) : Bit := if i+1 = j then 1 else 0

theorem tag_test (i j : ℕ) :
    Tour.test false id (tokens 2 (tag i)) j = atClass i j := by
  change Tour.test false id [i,i+1,0,0] j = atClass i j
  simp only [Tour.test,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    CharTwo.add_self_eq_zero,Tour.cmp,id_eq,Bool.false_eq_true,↓reduceIte,atClass]
  split_ifs <;> first | omega | simp [CharTwo.add_self_eq_zero]

theorem class_sum (i : ℕ) (x : Twins) :
    contacts (tokens 2 (tag i)) (tokens 3 (request x)) =
      atClass i x.1 + atClass i x.2 := by
  change Tour.query false id (tokens 2 (tag i)) [x.1,x.2,0,0,0,0,0,0] = _
  simp [Tour.query,tag_test,show atClass i 0 = 0 by simp [atClass]]

theorem tag_fits (h : i+1 < L) : Within 2 (tag i) L := by
  change ∀ j ∈ [i,i+1,0,0], j < L
  simp; omega

theorem request_fits {x : Twins} (a : x.1 < L) (e : x.2 < L) : Within 3 (request x) L := by
  change ∀ j ∈ [x.1,x.2,0,0,0,0,0,0], j < L
  simp; omega

theorem tag_repeat (i : ℕ) : order (tag i) = tag i := by
  simp [order,ordered,tag]

theorem family_eq (i w j : ℕ) :
    Classes.family (i*(2*Bounds.bits w)+j) = Classes.family j := by
  unfold Classes.family Bounds.bits
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  have eq : i*2*32*w = 4*(i*16*w) := by ring
  rw [eq]
  rw [show (4*(i*16*w)+j)/2%2 = j/2%2 by omega]

def select (c : ℕ) :=
  Cost.bind (Cost.div c 2) fun i => Cost.bind (Cost.mod i 2) fun j => Cost.eq j 1

theorem select_expr : Expr Bit select := by certify_cost
theorem select_eq (c : ℕ) : select c = (Classes.family c,5) := rfl

theorem badge_scalar : Scalar Bit Badge := by certify_cost
theorem rays_scalar : Scalar Bit Rays := by certify_cost

end GMP.Queries.Tracks
