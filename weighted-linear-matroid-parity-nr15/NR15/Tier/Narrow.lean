import NR15.Tier.MarketCells
import NR15.Tier.SliceSame
import NR15.Tier.SliceLimit
import NR15.Tier.SliceFront
/-! A bounded read retains precisely the stars whose actual black
mass is at most the gate. The common ledger is indexed by physical
axes and includes the unchanged address maps for larger stars. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}

structure Narrow (F : Type) [Field F] [DecidableEq F] where
  d : Desk F
  gate : ℕ

namespace Narrow
variable (a : Narrow F) (α : Passes F σ) (β : SignedTerminal.Solver α)
abbrev n := a.d.n
abbrev J := a.d.J
def Small (i : a.J) := rows (a.d.box i) ≤ a.gate

def accepted (j : ℕ) := decide (0 < a.d.load j ∧
  rows (hand a.d.t.pairs a.d.book j) ≤ a.gate)

theorem accepts (j : ℕ) (h : j < a.n) :
    a.accepted j = true ↔ ∃ i : a.J, key i = j ∧ a.Small i := by
  rw [accepted,decide_eq_true_eq,a.d.active _ h]
  constructor
  · rintro ⟨⟨i,rfl⟩,b⟩
    exact ⟨i,rfl,b⟩
  rintro ⟨i,rfl,b⟩
  exact ⟨⟨i,rfl⟩,b⟩

abbrev request := (a.d.request,a.gate)
abbrev X := cabinet (warehouse a.d.x)
def book : Book F := (a.d.book.1,a.d.book.2.1,a.d.book.2.2.1,Wire.Reader.shell a.X)
def rect := Wire.Reader.rectangles a.X
def memo : Packet F :=
  ((a.n,Digit.height a.d.x),a.book,census a.d.t.pairs a.book,reverse a.d.t.pairs a.book)
def record := (a.memo,a.gate,a.rect)

def cell (j : ℕ) : Saved F :=
  if h : ∃ i : a.J, key i = j ∧ a.Small i then a.d.data α β h.choose else Deal.seed

def vault : Vault F :=
  (a.memo.1,a.book,a.memo.2.2.1,a.memo.2.2.2,tab Deal.seed a.n (a.cell α β))

theorem cell_eq {i : a.J} (u : a.Small i) :
    a.cell α β (key i) = a.d.data α β i := by
  have h : ∃ k : a.J, key k = key i ∧ a.Small k := ⟨i,rfl,u⟩
  rw [cell,dite_eq_left h,key_inj h.choose_spec.1]

theorem saved {i : a.J} (u : a.Small i) :
    Vault.saved (a.vault α β) (key i) = a.d.data α β i :=
  (tab_in Deal.seed (a.cell α β) (pivot i).isLt).trans (a.cell_eq α β u)

theorem shell (i : a.J) :
    Vault.cell (a.vault α β) (key i) = Cell.skeleton (a.d.box i) := by
  change packets a.book (census a.d.t.pairs a.book) _ = _
  rw [packets_eq]
  rfl

theorem dims (i : a.J) :
    rows (a.d.box i) =
      (Bands.rows (Bands.Level.row a.X a.n) (Bands.fiber (currentPin a.n a.X) (pivot i))).card :=
  (a.d.localize i).site.total.symm

end Narrow
end NR15.Tier.Market

