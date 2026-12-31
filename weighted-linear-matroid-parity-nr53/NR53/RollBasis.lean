import NR53.RollMatrix
import NR53.ModelLegs

/-! The row labels include the last private row for every wire.
Both its price and its cut memberships come from the same address. -/
set_option autoImplicit false
namespace NR53.Phys.Roll
open Matrix Finset Skew Skew.Hubs Front
variable {F : Type} [Field F] {n : ℕ}

section
variable {V : Type} {r p : ℕ} {A : Mat F r p} {w : Fin p → ℤ} {J : Selection p}
    {f : File F} {Z : Table F p f.1 V} {loc : V → Addr}
open Phase
variable {m : Mem ℕ} {a : Fin p × Bool ≃ Fin n} {g : ↥J × Bool ≃ Fin r}

namespace Reads
variable (b : Lines g a)

include b

end Reads

/-! Decode the four sorts of columns separately. Basis units
and private units are explicitly initialized as well. -/
section

theorem ident (F : Type) [Field F] (i j : Fin n) :
    unit F i.val j.val = Pi.basisFun F (Fin n) j i := by
  by_cases y : i = j
  · simp [unit,y]
  simp [unit,y,show i.val ≠ j.val from fun z => y (Fin.ext z)]

theorem at_leg (j : ℕ) (b : Bool) :
    (2*j+leg b)/2 = j ∧ (2*j+leg b)%2 = leg b := by
  cases b <;> simp only [leg,↓reduceIte,Bool.false_eq_true] <;> omega

namespace Reads
variable (b : Lines g a) (q : Order J r m a)

end Reads

end

end

/-! Obtain an actual sheet from any full optimum. Its proof
uses the chart order only to relate array indices to pair labels. -/
section
open Reprice Phase
variable [DecidableEq F] {x : Input F} {v : Mem Bool}

def labels (x : Input F) (v : Mem Bool) :=
  let a := Ordinary.roster (current x v)
  tab 0 x.pairs (location v a (Ordinary.backIds a))

omit [DecidableEq F] in
theorem ordering (q : CompletePairs x.matrix (x.decode v)) (o : Sorted x v) :
    Order (x.decode v) x.rows (labels x v) (axisMap o) := by
  let a := Ordinary.roster (current x v)
  have r : Ordinary.rowCount a = x.rows := by
    have u := Fintype.card_congr o.units
    simp only [Fintype.card_fin,Fintype.card_coe,card_empty] at u
    have g := o.rows
    unfold Ordinary.rowCount a
    omega
  refine ⟨?_,?_,q.2⟩
  · intro i b
    rw [labels,tab,ite_eq_left i.isLt,locate o]
    rfl
  intro i b
  change (o.place (Ordinary.realName i b)).val < _ ↔ _
  by_cases t : i ∈ x.decode v
  · exact iff_of_true (lt_of_lt_of_eq (o.row_loc (.inl (⟨i,t⟩,b))).1 r) t
  exact iff_of_false (not_lt.mpr (le_trans r.ge (o.col_loc i t b).1)) t

end

end NR53.Phys.Roll
