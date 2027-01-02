import NR15.Flag.AtlasJoin
import NR15.Flag.AtlasPacked
import NR15.Flag.VaultPayment
import NR15.Flag.OrderedCrownPanel

/-! Readout for the topmost terminal solve, in physical order.
The coordinates of dark and pale slots are unchanged. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Summit
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R : ℕ}



open Course Sight Vault Atlas Echo
variable {δ : ℝ} {u : Bool}

variable {i j k h l t : ℕ}

abbrev Pack (F : Type) := Shelf F × ℕ × ℕ × ℕ × ℕ
def load (M : Fold.Panel F) (z : Course.State F) (N R : ℕ) : Pack F :=
  ((M,z),N,R,Course.count N,Course.visits N R)
def read (a : Pack F) : Vault.Pack F := (a.1,a.2.1,a.2.2.2.2)
def all (a : Pack F) : Atlas.Frame F :=
  ((a.1,a.2.1,a.2.2.1,a.2.2.2.1),fun _ => true)
def ink (a : Pack F) := tab false a.2.1 (fun i => decide (i < a.2.2.1))
def boss (a : Pack F) := (Fold.Panel.cabinet a.1.1).1.1.1.1.2.1
def trial (a : Pack F) := 0 - (Fold.Panel.cabinet a.1.1).1.1.2.1
def book (a : Pack F) := Vault.deliver (read a)
def panel (a : Pack F) : Numerical.Panel F :=
  ((Atlas.joined (all a),Atlas.trial (all a)),(Palette.series a.2.1,ink a,boss a),
    ((book a).1,(book a).2.1,trial a),0)
def output (a : Pack F) : Crown.Output F :=
  Crown.out (panel a) (book a).2.2

def core (N R : ℕ) := (N+1:ℝ)*(R+1:ℝ)
def cost (δ : ℝ) (N R : ℕ) :=
  Parcel.tax δ N R (Course.count N)+Vault.bill N R+2*core N R

def Fits (δ : ℝ) (a : Pack F) (t : ℝ) :=
  1 ≤ t ∧ Vault.Fits (read a) t ∧ Atlas.ready δ (all a) ∧
    Atlas.fee δ (all a) ≤ t ∧ core a.2.1 a.2.2.1 ≤ t ∧ (panel a).charge ≤ t

end NR15.Flag.Ordered.Bottom.Pass.Summit
