import NR53.PackSlots
import NR53.GroupSites

/-! Compute a recovery card per axis from its owner, row bit, price and relative address. Bypassing a candidate is allowed exactly when both scalar grade sums vanish. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F]
open Skew Skew.Hubs Skew.Fan Force Front
variable {x : Board} {U H : Type} {D : Skew.Family F (Fin x.n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin x.n}
open Recovery Rack
variable {π σ : Fin x.n → ℤ} {v : Mem ℤ} {c : Mem ℕ} {d : Deck}
def sign (b : Bool) : ℤ := if b then 1 else -1
def spare : Card := ((false,false,false),0,0,false,0)

def Board.card (x : Board) (v : Mem ℤ) (c : Mem ℕ) (j : ℕ) : Card :=
  ((false,x.row j,x.live j && !x.isHead j),x.owner j,v j,
   decide (v (x.owner j)+v j = 0) && (x.row (x.owner j) ^^ x.row j),c j)

def Board.deck (x : Board) (v : Mem ℤ) (c : Mem ℕ) : Deck :=
  (x.n,tab spare x.n (x.card v c))

structure Reads (d : Deck) (x : Board) (v : Mem ℤ) (c : Mem ℕ) : Prop where
  le : x.n ≤ d.1
  card : ∀ i : Fin x.n, d.2 i.val = x.card v c i.val
  after : ∀ i < d.1, x.n ≤ i → d.flex i = false

theorem reads (x : Board) (v : Mem ℤ) (c : Mem ℕ) :
    Reads (x.deck v c) x v c := by
  refine ⟨le_rfl,fun i => tab_in spare (x.card v c) i.isLt,?_⟩
  intro i t u;exact (Nat.not_le.mpr t u).elim

namespace Reads
variable (t : Reads d x v c)
include t

theorem row (i : Fin x.n) : d.row i.val = x.row i.val := by
  rw [Deck.row,t.card];rfl

theorem num (i : Fin x.n) : d.num i.val = c i.val := by
  rw [Deck.num,t.card];rfl

theorem typed (h : Ready x R S) (p : ∀ i, v i.val = π i)
    (r : ∀ i, σ i = sign (x.row i.val)) :
    Groups.Typed d R S π σ := by
  have u (i : Fin x.n) : d.flex i.val = true ↔ R.ofAxis i ∈ S ∧ i ≠ center R i := by
    simp only [Deck.flex,t.card,Board.card,Bool.and_eq_true,Bool.not_eq_true',h.live,
      ← Bool.not_eq_true,h.head]
    exact and_congr_right (fun _ => not_congr eq_comm)
  refine ⟨t.le,fun i q g => lt_of_not_ge (fun l => Bool.false_ne_true
    ((t.after i q l).symm.trans g)),u,?_,?_,?_,?_⟩
  · intro i _
    rw [Deck.owner,t.card];exact h.owner i
  · intro i _
    rw [Deck.grade,t.card];exact p i
  · intro i _
    rw [t.row];exact r i
  intro i _
  rw [Deck.bypass,t.card]
  change (decide (v (x.owner i.val)+v i.val = 0) && (x.row (x.owner i.val) ^^ x.row i.val)) = true ↔
    π (center R i) + π i = 0 ∧ σ (center R i) + σ i = 0
  rw [h.owner,p,p,r,r,Bool.and_eq_true,decide_eq_true_eq]
  refine and_congr_right fun _ => ?_
  cases x.row (center R i).val <;> cases x.row i.val <;> decide

end Reads

end NR53.Packing
