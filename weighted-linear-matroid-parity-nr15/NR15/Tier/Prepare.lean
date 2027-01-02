import NR15.Tier.Board

/-!
One interval. Materialize its static pivot mask, lifting matrix and
residual. Carry slot zero in all cases so numerical arrays keep a
positive dimension even when no time is occupied.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Stream
open NR53 NR53.Skew Matrix Finset
variable {F : Type} [Field F] [DecidableEq F]

def carryMask (n : ℕ) (u p : Mem Bool) :=
  tab false n (fun i => decide (i = 0) || (u i && !p i))

def squareProduct (n : ℕ) (X Y : Grid F) := wide ((n,n),X,Y) n

omit [DecidableEq F] in
theorem square_product_eq (n : ℕ) (X Y : Grid F) :
    block n n (squareProduct n X Y) = block n n X * block n n Y := by
  ext i j
  simp [squareProduct,wide,block,Matrix.mul_apply,dot]

abbrev Plan (F : Type) := (Mem Bool × Index) × Grid F × Grid F

namespace Board
variable (x : Board F)

def selection := pivotMask x.n (mask x.n x.X x.fixed)
def picked := ids x.n x.selection
def carry := carryMask x.n x.present x.selection
def next := index x.carry x.n
def width := x.next.1
def lifted := solver x.n x.X x.selection
def shrunk := squareProduct x.n x.X x.lifted

def plan : Plan F := ((x.selection,x.next),x.lifted,x.shrunk)

theorem slot : Indexed x.carry x.n x.next := indexed _ _

def old : Fin x.width → Fin x.n := mapSlot x.slot

theorem inject : Function.Injective x.old := map_inj _

theorem active (i : Fin x.n) : i ∈ ids x.n x.carry ↔
    i.val = 0 ∨ i ∈ x.union \ x.picked := by
  simp [carry,carryMask,union,picked]

theorem contains : x.union \ x.picked ⊆ ids x.n x.carry :=
  fun i h => (x.active i).mpr (Or.inr h)

theorem inside (j : Fin x.n) (h : j ∈ x.union \ x.picked) :
    ∃ k, x.old k = j := by
  change j ∈ Set.range (mapSlot x.slot)
  rw [map_range]
  exact x.contains h

variable {x}

theorem Valid.nonempty (h : x.Valid) : 0 < x.width := by
  rw [width,slot_card x.slot]
  exact card_pos.mpr ⟨⟨0,h.pos⟩,(x.active _).mpr (Or.inl rfl)⟩

theorem Valid.piv (h : x.Valid) : Pivots x.A x.core x.picked :=
  pivots x.n x.X x.fixed h.alt

theorem Valid.bound (h : x.Valid) : x.width ≤ 4*x.t + 2 := by
  have n : (x.union \ x.picked).card ≤ 4*x.t + 1 := by
    by_cases a : ∃ i, x.Asks i
    · obtain ⟨i,hi⟩ := a
      have g := h.piv.width_union (x.core_subset hi) (h.query _ hi) (x.set_subset hi)
      have e := (card_le_card x.varying).trans (h.variation 0 x.t (by simp))
      omega
    · have e : x.union = ∅ := by
        ext r
        simp [union_iff]
        intro i u
        exact False.elim (a ⟨i,u⟩)
      simp [e]
  have sub : ids x.n x.carry ⊆ insert ⟨0,h.pos⟩ (x.union \ x.picked) := by
    intro r hr
    rw [mem_insert]
    exact ((x.active _).mp hr).imp_left Fin.ext
  rw [width,slot_card x.slot]
  have := (card_le_card sub).trans (card_insert_le _ _)
  omega

theorem Valid.lift (h : x.Valid) : block x.n x.n x.lifted = Stream.lift x.A x.picked :=
  solver_eq h.piv

theorem Valid.shrink (h : x.Valid) : block x.n x.n x.shrunk = residual x.A x.picked := by
  rw [shrunk,square_product_eq,h.lift]
  rfl

end Board
end NR15.Tier.Stream
