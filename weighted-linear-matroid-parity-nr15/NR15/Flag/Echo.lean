import NR15.Flag.SightReady

/-! One layer of numerical replay on an arbitrary bank of
external forms. The downward pass erases all current pivots,
the upward pass plays the compiled script once. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Echo
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R n i j k l s t v w a b c : ℕ}
    {z : Ids}



open Sight
variable {δ : ℝ} {u : Bool}

abbrev Params := ℕ × ℕ × Bool
abbrev Input (F : Type) := Params × Site F × Grid F
abbrev Save (F : Type) := ℕ × Archive F
abbrev Back (F : Type) := Input F × Save F × Grid F

def D (p : Params) := Wave.requests p.1 p.2.1 p.2.2
def W (p : Params) := dim p.1 p.2.1 p.2.2
def bank (a : Input F) : Wave.Bank F :=
  (D a.1,table a.2.1,(fun _ => size a.2.1),a.2.2)
def down (a : Input F) := cut (bank a) (W a.1)
def tray (a : Back F) : Tray F :=
  Sight.tray a.1.2.1.1 a.1.2.1.2 a.1.1.2.2 a.1.1.1 a.2.1.1 (bank a.1) a.2.2
def log (a : Back F) : PanelLog F := (a.1.2.1,a.2.1.2)
def scene (a : Back F) : Patch.Scene F :=
  Patch.scene a.1.1.1 a.2.1.1 0 (size a.1.2.1) a.1.1.2.2 a.2.1.2
def request (a : Back F) : Patch.Request F :=
  ((scene a,(bank a.1).2),Palette.series (D a.1.1),prefill (Echo.tray a))
def up (a : Back F) :=
  let U := modes (log a)
  let V := Patch.invoke (request a)
  rectangle (D a.1.1) (W a.1.1) (fun k i =>
    combine (U i) (a.2.2 k i) (a.1.2.2 k i) (V k))

def area (p : Params) := ((D p:ℝ)+1)*((W p:ℝ)+quota p.2.1+1)
def cost (δ : ℝ) (p : Params) :=
  ((p.1:ℝ)+1)*((quota p.2.1:ℝ)+1) + area p +
    Patch.fee δ (allowance p.1 p.2.1 p.2.2) (quota p.2.1) (D p) (quota p.2.1)

def Fits (δ : ℝ) (a : Back F) (t : ℝ) :=
  (size a.1.2.1:ℝ)*((a.1.1.1:ℝ)+1) ≤ t ∧
  (∀ j < size a.1.2.1, Bundle.count (lastCard (log a) j).1 ≤ a.1.1.1) ∧
  area a.1.1 ≤ t ∧ (size a.1.2.1:ℝ) ≤ t ∧
  (D a.1.1:ℝ)*effort (Echo.tray a) ≤ t ∧
  Patch.service δ (request a) (Patch.invoke (request a)) t

end NR15.Flag.Ordered.Bottom.Pass.Echo
