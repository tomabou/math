import NR15.Tier.WqOrder
import NR15.Canopy.Next
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cedar

open NR53 NR53.Front NR53.Phys NR53.Phys.Roll NR53.Phys.Reader NR53.Phys.Reader.Collect
open NR53.Branched NR53.Branched.Refill NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l t r s b : ℕ}
  {z : Layer F} {f g y : Replace.Packet F}
  {i j : Fin n} {x : Refill.File F} {a : Fin n → Fin n} {p : Fin n → ℤ}
  {S : Set (Fin n)} {h : Fin n → Pile F} {d : Plate F n}
  {u v : Pile F}


def Narrow (x : Refill.File F) (n k : ℕ) :=
  ∀ j : Fin n, (x.flags k).1 = j.val → ∀ i : Fin n, Selected x n k i →
    x.vectors k i.val ≠ 0 → x.price n k i - x.price n k j < 2*(x.flags k).2.2.2.1

/-- A second reading in the natural order uses the same pivot on every row.
The ranking and price comparisons in this condition refer to the archived
coefficients, independently of the contacts outside each group. -/
def Canonical (z : Depot F) :=
  ∀ (n : ℕ) [NeZero n], z.1.1.1.1.1 = n →
    ∃ x : Refill.File F, x.tape = initialArchive z ∧
      (∀ i : Fin n, x.table.2 i.val = leafPrice n (Branched.start z 0) i) ∧
      Vote.Rated x n ∧ ∀ k < x.count, Narrow x n k


end NR15.Cedar
