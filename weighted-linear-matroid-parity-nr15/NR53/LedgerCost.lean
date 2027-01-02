import NR53.LedgerMove
import NR53.LedgerProgram

/-! Recording all newly folded branches and all physical resets obeys the same asymptotic price as the numerical motion. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
section
open Front Forest Phase Locations Graph
variable {I : Type*} {F : Type} [Field F] [DecidableEq F]
  {M : I → ℕ}
  {live : I → Mem Bool} {T : I → ℝ}
open Packing

abbrev Routine (F : Type) := CarryIn F × ℕ × ℕ × Bool

def readNext (z : Routine F) (a : CarryOut F) : Reading F :=
  requestAt a.1.1.2.1 a.2 z.1.1.1.1.1.1 z.1.1.1.1.1.2 z.1.1.2.2.2 z.2

def ask (z : Routine F) := readNext z (transport z.1)
def roundFee (k : ℕ) (δ : ℝ) (z : Routine F) :=
  bill z.1.1.1 + Reading.bill k δ (ask z)

/-! The same program computes the numerical motion, its directory and the ordinary exchange. The code receives no proof objects. -/
section
open Recovery.Extract
variable {k : ℕ} {δ : ℝ}

abbrev Reader (F : Type) := Reading F → Recovery.Extract.Readout F
abbrev Receipt (F : Type) := CarryOut F × Recovery.Extract.Readout F

def execute (d : Reader F) (z : Routine F) : Receipt F :=
  (transport z.1,d (ask z))

def Usable (z : Routine F) :=
  Bounded z.1.1.1 ∧ ∃ (h : ℕ) (A : Mat F (ask z).rows (ask z).pairs)
    (w : Fin (ask z).pairs → ℤ) (P : Prices (ask z).rows h), (ask z).Fits A w P

structure Service (k : ℕ) (δ : ℝ) (d : Reader F) : Prop where
  valid : ∀ (x : Reading F) {h : ℕ} {A : Mat F x.rows x.pairs} {w : Fin x.pairs → ℤ}
    {P : Prices x.rows h}, x.Fits A w P → Report k x.plan A w P (d x)
  paid : Paid F (fun i : {z : Routine F // Usable z} => i.val)
    (fun i => execute d i.val) (fun i => roundFee k δ i.val)
  reads : Paid F (fun i : {z : Routine F // Usable z} => ask i.val)
    (fun i => d (ask i.val)) (fun i => Reading.bill k δ (ask i.val))

end

end

end NR53.Branched
