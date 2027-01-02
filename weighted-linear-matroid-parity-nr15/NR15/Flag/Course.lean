import NR15.Flag.ParcelBill
import NR15.Flag.ParcelLive

/-! Iterate the chronological solver over logarithmic levels.
The initialized address range reserves all physical axes and
all input labels. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Course
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R : ℕ}



open Sight Echo Parcel
variable {δ : ℝ} {u : Bool}

variable {n i j k t b l : ℕ}

variable {J : Relay.Solver F}

abbrev Task (F : Type) := Fold.Panel F × ℕ × ℕ × ℕ
abbrev State (F : Type) := ℕ × Archive F × Echo.Book F
def dummy : Card :=
  (((0,fun _ => 0),(fun _ => false),(fun _ => 0),fun _ => 0),fun _ => 0)
def blank (F : Type) [Field F] : Outlet F :=
  ((dummy,fun _ => TagTree.leaf 0),(Patch.blank F,Patch.blank F),0,fun _ => ((0,0),0,0))
def archive (F : Type) [Field F] (m : ℕ) : Archive F :=
  ((fun _ => dummy,tab (TagTree.leaf 0) m TagTree.leaf),fun _ => blank F)
def beginWith (x : Task F) : State F :=
  (x.2.1+x.2.2.2,archive F x.2.2.2,fun _ => (0,archive F 0))
def payload (x : Task F) (i : ℕ) (z : State F) : Source F × Archive F :=
  (Parcel.inputAt x.1 i x.2.1 x.2.2.1 z.1 z.2.2,z.2.1)
def storeAt (x : Task F) (i : ℕ) (z : State F) (G : Archive F) : State F :=
  (address x.2.1 z.1 (size (x.1,i)),G,store z.2.2 i (z.1,G))

def Step (J : Relay.Solver F) (δ : ℝ) (a : (Task F × ℕ) × State F)
    (b : State F) (t : ℝ) :=
  ∃ G, Parcel.Run J δ (payload a.1.1 a.1.2 a.2) G t ∧
    b = storeAt a.1.1 a.1.2 a.2 G
def count (N : ℕ) := logFactor N+1
def fare (δ : ℝ) (N R : ℕ) :=
  max (Parcel.dueCost δ N R (count N)) (Wave.payment δ N R)
def price (δ : ℝ) (N R m : ℕ) := ((m:ℝ)+1)+(count N:ℝ)*fare δ N R

def Solves (J : Relay.Solver F) (δ : ℝ) (x : Task F) (y : State F) (t : ℝ) :=
  price δ x.2.1 x.2.2.1 x.2.2.2 ≤ t ∧ ∃ Z : ℕ → State F,
    Z 0 = beginWith x ∧ Z (count x.2.1) = y ∧
    ∀ i < count x.2.1, Step J δ ((x,i),Z i) (Z (i+1)) (fare δ x.2.1 x.2.2.1)

end NR15.Flag.Ordered.Bottom.Pass.Course
