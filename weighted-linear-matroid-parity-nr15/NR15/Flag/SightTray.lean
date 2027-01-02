import NR15.Flag.SightCut

/-! Each row is seeded by scanning the light entries. Also
copy the previous pivot, which is the unique new heavy input
if the current slot has a heavy child. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Sight
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R n i j k l s t v w a b c : ℕ}
    {z : Ids}



abbrev Tray (F : Type) := (Site F × Bool) × (ℕ × ℕ) × Wave.Bank F × Grid F
def tray (M : Fold.Panel F) (ℓ : ℕ) (u : Bool) (N n : ℕ)
    (B : Wave.Bank F) (V : Grid F) : Tray F := (((M,ℓ),u),(N,n),B,V)
def fresh (x : Site F) (u : Bool) (t : ℕ) :=
  let v := Fold.Panel.lists x.1 (slot x t)
  if u then Fold.lightRows v else Fold.light v
def coming (a : Tray F) (t : ℕ) := fresh a.1.1 a.1.2 t
def base (a : Tray F) (t : ℕ) := address a.2.1.1 a.2.1.2 t
def spare (a : Tray F) (t : ℕ) := rawPivot a.1.1 (t-1)
def insert (a : Tray F) (k t : ℕ) (Y : Mem F) :=
  let i := spare a t
  store Y (base a t + i) (Patch.peek a.2.2.1.2 k t i)
def pour (a : Tray F) (k t : ℕ) (Y : Mem F) :=
  let z := coming a t
  scatter z.1 (fun j => base a t + z.2 j)
    (fun j => a.2.2.2 k (z.2 j)) (Sight.insert a k t Y)
def beginAt (a : Tray F) (k : ℕ) := scan (fun _ => (0:F)) (pour a k)
def prefill (a : Tray F) :=
  tab (fun _ => 0) a.2.2.1.1 (fun k => beginAt a k (size a.1.1))

def effort (a : Tray F) :=
  (∑ t ∈ range (size a.1.1), ((coming a t).1 + 1)) + 1
theorem nextAt (a : Tray F) (k t : ℕ) :
    beginAt a k (t+1) = pour a k t (beginAt a k t) := rfl

end NR15.Flag.Ordered.Bottom.Pass.Sight
