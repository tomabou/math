import NR15.Flag.WavePort

/-! Raw numerical input to a level. The two probe banks are
indexed respectively by physical dark and white row addresses.
Each pale list records the start of its additional three probes
per pair. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Wave
open NR53 NR53.Phys NR53.Phys.Bands NR15.Run Finset Numerical Pale
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R n i j k l s t v w a b c : ℕ} {δ : ℝ}


abbrev Extra := Ids × ℕ
abbrev Duo (A : Type) := A × A
abbrev Feed (F : Type) :=
  ((Fold.Panel F × ℕ) × ℕ × ℕ × ℕ) × Duo (Bank F) × Mem Extra
abbrev State (F : Type) := (Feed F × Archive F) × (ℕ × ℕ) × Duo (Grid F)

def panel (d : Feed F) := d.1.1.1
def level (d : Feed F) := d.1.1.2
def width (d : Feed F) := d.1.2.1
def rank (d : Feed F) := d.1.2.2.1
def start (d : Feed F) := d.1.2.2.2
def choice {A : Type} (x : Duo A) (u : Bool) := if u then x.2 else x.1
def bank (d : Feed F) := choice d.2.1
def schedule (d : Feed F) := d.2.2
def order (d : Feed F) := Fold.Panel.order (panel d) (level d)
def place (d : Feed F) (i : ℕ) := (order d).2 i
def trialId (d : Feed F) (i : ℕ) := rank d+i
def pending (d : Feed F) (i : ℕ) := 3*(schedule d i).1.1
def offset (d : Feed F) (i : ℕ) := (schedule d i).2
def sample (d : Feed F) (i : ℕ) (V : Duo (Grid F)) : Signals F :=
  ((V,V.1 (trialId d i)),(schedule d i).1,tab (fun _ => 0) (pending d i) (fun j => V.2 (offset d i+j)))

def feeds (x : State F) := x.1.1
def data (x : State F) := x.1.2
def lo (x : State F) := x.2.1.1
def hi (x : State F) := x.2.1.2
def values (x : State F) := x.2.2
def position (x : State F) := place (feeds x) (lo x)
def ask (x : State F) := sample (feeds x) (lo x) (values x)
def request (x : State F) := wireIn (panel (feeds x)) (position x)
  (address (width (feeds x)) (start (feeds x)) (lo x)) (data x) (ask x)
def conclude (x : State F) (o : Outlet F) : State F :=
  ((feeds x,push (data x) (position x) (lo x) o),x.2)
def half (x : State F) := (hi x-lo x)/2
def mid (x : State F) := lo x+half x
def left (x : State F) : State F := (x.1,(lo x,mid x),values x)
def send (x : State F) (G : Archive F) (u : Bool) : Port F :=
  ((Patch.scene (width (feeds x)) (start (feeds x)) (lo x) (half x) u G,hi x),
    bank (feeds x) u,choice (values x) u)
def right (x : State F) (G : Archive F) (V : Duo (Grid F)) : State F :=
  ((feeds x,G),(mid x,hi x),V)

def Work (J : Relay.Solver F) (δ : ℝ) (x y : State F) (t : ℝ) :=
  1 ≤ t ∧ ∃ o, (pending (feeds x) (lo x):ℝ) ≤ t ∧
    (∃ b, Submit J δ (request x) o b ∧ b ≤ t) ∧ y = conclude x o
def Leaf (J : Relay.Solver F) (δ : ℝ) (x y : State F) (t : ℝ) :=
  if lo x < hi x then Work J δ x y t else 1 ≤ t ∧ x = y
def Cross (δ : ℝ) (z : State F × State F) (y : State F) (t : ℝ) :=
  ∃ V : Duo (Grid F), Sends δ (send z.1 (data z.2) false) V.1 t ∧
    Sends δ (send z.1 (data z.2) true) V.2 t ∧
    y = right z.1 (data z.2) V

end NR15.Flag.Ordered.Bottom.Pass.Wave
