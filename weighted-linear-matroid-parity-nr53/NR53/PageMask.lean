import NR53.PageLines
import NR53.PackSlots
import NR53.PackCard

/-! Record each active axis at its output bit and add two fixed gate records. All unused axes have zero selectors. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F]
open Skew Skew.Hubs Skew.Fan Force Front
variable {x : Board} {U H : Type} {D : Skew.Family F (Fin x.n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin x.n}
open Recovery Recovery.Book
variable {b : Bool}
open Recovery.Groups Recovery.Pins
variable {g : Grid F} {v : Mem ℤ} {l : Mem Pointer} {t : ℕ} {u : Bool}
namespace Board
variable (x : Board)
def chooseAt (i : ℕ) : Selector :=
  if x.live i then
    if x.busy i then (2,back x.shared i)
    else (1,x.pureNum (x.owner i))
  else (0,0)

def switches := tab (0,0) x.n x.chooseAt

def gate (u : Bool) (t : ℕ) : Card := ((true,u,false),0,0,false,t)

def booklets (v : Mem ℤ) (u : Bool) : Deck :=
  (x.n+2, store (store (x.deck v x.ids).2 x.n (gate u 1)) (x.n+1) (gate false 0))

theorem cardAt (i : Fin x.n) :
    (x.booklets v u).2 i.val = x.card v x.ids i.val := by
  simp only [booklets,store,ite_eq_right (by omega : i.val ≠ x.n+1),ite_eq_right i.isLt.ne,
    deck,tab_in _ _ i.isLt]

theorem fixedCard : (x.booklets v u).2 x.n = gate u 1 := by simp [booklets,store]

theorem probeCard : (x.booklets v u).2 (x.n+1) = gate false 0 := by simp [booklets,store]

theorem cards : Reads (x.booklets v u) x v x.ids := by
  refine ⟨Nat.le_add_right _ _,x.cardAt,fun i h t => ?_⟩
  change i < x.n+2 at h
  rcases (by omega : i = x.n ∨ i = x.n+1) with rfl|rfl
  · rw [Deck.flex,x.fixedCard];rfl
  · rw [Deck.flex,x.probeCard];rfl

theorem beyond (j : ℕ) (e : x.n ≤ j) : x.switches j = (0,0) := tab_out _ _ e

end Board

end NR53.Packing
