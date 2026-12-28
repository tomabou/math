import GMP.Queries.Tracks.Issued

/-!
# Addressing the threshold of an earlier two-column pivot

The dispatch block is shared by two variants of each row. One cell
of the tape stores exactly eight scalar positions. The function
`Anchor.select` accounts for access to the requested one.
-/

namespace GMP.Queries.Thresholds

open GMP.Cost GMP.Structures GMP.Tour GMP.Tour.History
open Anchor (Tuple tokens Within Item Cuts)
open Keys (Bit)
open Ranks (Port CutAt)
open GMP.Panels.Dispatch (Request)
open Levels Channels
open Tracks (Badge Pairs Signal Sides Ledger Source Memory span)

variable {n m Q bits d b h L t i j x H : ℕ} {G : Instance (Fin n) (Fin m)}
  {D : Data} {a : Times} {R E V : Type}
  {c : ℕ} {P : Item Badge → Prop} {r : GMP.Panels.Dispatch.Request} {u : Badge} {y : E}
  {l l' : Ledger G} {ids : Array ℕ} {p : Source E} {e : Sides} {B : Frame}
  {f : Badge → Bit} {w : Signal}


abbrev Book := (ℕ × ℕ) × Array (Tuple 3)

def level (n c : ℕ) := (c / (2*span n))/2

theorem lane_level {b : Bool} (hj : j < 2*span n) :
    level n ((2*d+b.toNat)*(2*span n)+j) = d := by
  have eq := Nat.add_mul_div_left j (2*d+b.toNat) (Nat.zero_lt_of_lt hj)
  rw [level,Nat.add_comm,Nat.mul_comm (2*d+b.toNat),eq,Nat.div_eq_of_lt hj]
  have := Bool.toNat_le b
  omega

def cell (q : Array (Tuple 3) × ℕ) := Cost.read q.1 q.2 (Anchor.zero 3)

theorem cell_expr : Expr Bit cell :=
  .read (Anchor.tuple _) (.fst .arg) (.snd .arg) (.lit (Anchor.tuple _) _)

def locate (z : Book × ℕ × ℕ × ℕ) : Run ℕ :=
  Cost.bind (Cost.div z.2.2.1 z.1.1.2) fun b =>
  Cost.bind (Cost.div b 2) fun k =>
  Cost.bind (Cost.mul z.2.1 z.1.1.1) fun i =>
  Cost.bind (Cost.add i k) fun j =>
  Cost.bind (cell (z.1.2,j)) fun v =>
    Anchor.select 3 (v,z.2.2.2)

theorem locate_expr : Expr Bit locate := by
  certify_cost [cell_expr,Anchor.select_expr 3]

def position (K : Book) (i c j : ℕ) :=
  (Anchor.select 3 ((K.2[i*K.1.1+c/K.1.2/2]?).getD (Anchor.zero 3),j)).1

theorem locate_spec (K : Book) (i c j : ℕ) :
    (locate (K,i,c,j)).1 = position K i c j ∧ (locate (K,i,c,j)).2 ≤ 22 := by
  refine ⟨rfl,?_⟩
  have t := Anchor.select_cost 3 ((K.2[i*K.1.1+c/K.1.2/2]?).getD (Anchor.zero 3)) j
  simp only [locate,Cost.bind,Cost.mul,Cost.div,Cost.add,cell,Cost.read]
  omega

abbrev Journal := ℕ → ℕ → Tuple 3

structure Listed (n H t : ℕ) (U : Journal) (K : Book) : Prop where
  high : K.1.1 = H
  bits : K.1.2 = 2*span n
  length : K.2.size = t*H
  cells : ∀ j < t, ∀ d < H, K.2[j*H+d]? = some (U j d)

variable {U : Journal} {K : Book}

theorem Listed.get (q : Listed n H t U K) (old : i < t) (gate : level n c < H) (j : ℕ) :
    position K i c j = (Anchor.select 3 (U i (level n c),j)).1 := by
  rw [position,q.high,q.bits,← level,q.cells i old _ gate]
  rfl

end GMP.Queries.Thresholds
