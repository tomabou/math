import NR53.WideLabPackHigh
import NR53.BisectCost

/-! The first affected record for one coordinate within one interval is found by binary search. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Pack
open Finset Matrix Skew Front Nested Postorder.Split Postorder.Split.Pages
open Contacts.Remap.Runs
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {i j k l n m o t r b a q : ℕ} {ι : Type*} {T : ι → ℝ}
  {p : Mem ℕ} {d : Table} {f f₀ f₁ : Mem Bool} {w : Ids}

open Branched.Reduce
variable {x : Strip}

local notation "pt" => Postorder.Split.cut

open NR53.Branched NR53.Branched.Refill
variable {y : Refill.File F} {v : Fast.Ranges}

open Phys.Bands
variable {z : Postorder.Job F} {u : Ids}

abbrev Board := Strip × ℕ
namespace Board
variable (a : Board)
abbrev span := a.2
abbrev count := a.1.count
def present (d : Table) (k i o : ℕ) :=
  if decide (o < pt d k) then false else
  if decide (o < pt d (k+1)) then a.1.mask o i else true
def first (d : Table) (k i : ℕ) := Bisect.boundary (a.present d k i) a.count
def row (d : Table) (k : ℕ) := tab 0 a.span (a.first d k)
def grid (d : Table) := tab (fun _ => 0) d.1 (a.row d)

theorem grid_read (b : k < d.1) (e : i < a.span) :
    a.grid d k i = a.first d k i := by
  rw [grid,tab_in _ _ b,row,tab_in _ _ e]

end Board
variable {a₀ : Board}

theorem Pieces.gate (g : Pieces a₀.1 a₀.span r d)
    (b : k < d.1) (e : i < a₀.span) :
    pt d k ≤ a₀.grid d k i ∧ a₀.grid d k i ≤ pt d (k+1) ∧
    ∀ o, pt d k ≤ o → o < pt d (k+1) →
      (a₀.1.mask o i = true ↔ a₀.grid d k i ≤ o) := by
  have u : pt d (k+1) ≤ a₀.count := g.blocks.upper b
  have s := g.blocks.step _ b
  have t := Bisect.spec (show a₀.present d k i a₀.count = true by
    simp [Board.present,show ¬a₀.count < pt d k by omega,show ¬a₀.count < pt d (k+1) by omega])
  rw [Board.grid_read _ b e]
  let q := a₀.first d k i
  have z : a₀.present d k i q = true := t.2.1
  have y : 0 < q → a₀.present d k i (q-1) = false := t.2.2
  simp only [Board.present,decide_eq_true_eq] at z y
  have low : pt d k ≤ q := by split at z <;> first | contradiction | omega
  have high : q ≤ pt d (k+1) := by
    by_contra! l
    specialize y (by omega)
    split_ifs at y <;> first | contradiction | omega
  refine ⟨low,high,?_⟩
  intro o a h
  change _ ↔ q ≤ o
  constructor
  · intro p
    by_contra! c
    specialize y (by omega)
    rw [ite_eq_right (by omega),ite_eq_left (by omega)] at y
    exact Bool.false_ne_true (y.symm.trans (g.grow _ b _ (q-1) a
      (by omega) (by rw [tip];omega) i e p))
  intro c
  rw [ite_eq_right (by omega),ite_eq_left (by omega)] at z
  exact g.grow _ b _ o low c (Nat.le_sub_one_of_lt h) i e z

end NR53.Wedge.Spin.Deferred.Ledger.Pack
