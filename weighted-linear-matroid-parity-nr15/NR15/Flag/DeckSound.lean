import NR15.Flag.DeckModel

/-! Lookup interfaces for the internal and root solvers. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Deck
open NR53 NR15.Run Finset NR15.Root.DNS Numerical
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {L : Type} [DecidableEq L] {N n j : ℕ}
    {ι : Type} {T : ι → ℝ}


def desk (x : Storage) (b : ℕ) : PairGrid.Desk := (x.1.1,x.1.2,b)
def shadeAt (x : Storage) := x.1.1.2
def ownerAt (x : Storage) := x.1.2
def rankAt (x : Storage) := x.2.1.1
def priceAt (x : Storage) := x.2.1.2
def refAt (x : Storage) := x.2.2


variable {d : I → Ledger F N L} {x : Input} {s p : I → ℤ} {f : I → ℕ} {e : Cells d → ℕ}
    (h : Source d s p f e x)
namespace Source
include h

theorem tone (i : Cells d) : shadeAt (build x) (e i) = shade d s i :=
  (pick_at false (·.1.1) h.records (named e i)).trans (congrArg (·.1.1) (h.data i))

theorem owner (i : Cells d) : ownerAt (build x) (e i) = e (up d i) :=
  (pick_at 0 (·.1.2) h.records (named e i)).trans (congrArg (·.1.2) (h.data i))

theorem order (i : Cells d) : rankAt (build x) (e i) = rank d i :=
  (pick_at 0 (·.2.1.1) h.records (named e i)).trans (congrArg (·.2.1.1) (h.data i))

theorem pay (i : Cells d) : priceAt (build x) (e i) = wage d p i :=
  (pick_at 0 (·.2.1.2) h.records (named e i)).trans (congrArg (·.2.1.2) (h.data i))

theorem serial (i : Cells d) : refAt (build x) (e i) = pointer d x f i :=
  (pick_at 0 (·.2.2) h.records (named e i)).trans (congrArg (·.2.2) (h.data i))

theorem grid (i : I) :
    PairGrid.Source (up d) (shade d s) e ⟨i,none⟩ (desk (build x) (row x (f i)).1.1) :=
  ⟨h.unique,h.records,h.tone,h.owner,h.hub i⟩

end Source
end NR15.Flag.Ordered.Deck

