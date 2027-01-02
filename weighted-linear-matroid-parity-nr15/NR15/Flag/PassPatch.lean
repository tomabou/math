import NR15.Flag.PassReplay

/-! Prepare an interval for replay. Each extra white input reads
two entries of a raw physical query. The next occurrence table
specifies exactly which of those entries must disappear. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass
open NR53 NR53.Phys NR53.Phys.Bands NR15.Run Finset Numerical Pale
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {I : Type*} {T : I → ℝ} {N n i j k l s t v w a b : ℕ}
namespace Patch


abbrev Mask (F : Type) := Grid ℕ × Mem ℕ × Grid F
abbrev Scene (F : Type) := ((ℕ × ℕ) × ℕ × ℕ) × Bool × Archive F
abbrev Request (F : Type) := (Scene F × Mask F) × Ids × Grid F

def width (c : Scene F) := c.1.1.1
def base (c : Scene F) := c.1.1.2
def first (c : Scene F) := c.1.2.1
def steps (c : Scene F) := c.1.2.2
def mode (c : Scene F) := c.2.1
def archive (c : Scene F) := c.2.2
def blocks (c : Scene F) (j : ℕ) := suffix ((archive c).2 j)
def length (c : Scene F) (j : ℕ) := if mode c then 0 else (blocks c j).1
def atTime (c : Scene F) (j : ℕ) := address (width c) (base c) j + 2*width c

def peek (m : Mask F) (r t i : ℕ) :=
  if m.1 t i < m.2.1 r then (0:F) else m.2.2 r i
def value (c : Scene F) (m : Mask F) (r j i : ℕ) :=
  Batch.estimate ((blocks c j).2 i) (peek m r (j+1))
def place (c : Scene F) (m : Mask F) (r j : ℕ) (Y : Mem F) :=
  scatter (length c j) (fun i => atTime c j + i) (value c m r j) Y

def add (c : Scene F) (m : Mask F) (r : ℕ) (Y : Mem F) :=
  scan Y (fun i => place c m r (first c + i))
def line (c : Scene F) (m : Mask F) (r : ℕ) (Y : Mem F) :=
  add c m r Y (steps c)
def altered (q : Request F) := fun r => line q.1.1 q.1.2 r (q.2.2 r)
def refresh (q : Request F) :=
  scatter q.2.1.1 q.2.1.2 (fun i => altered q (q.2.1.2 i)) q.2.2

def blank (F : Type) [Field F] : Script.Act F :=
  (((0,fun _ => 0),fun _ => false),fun _ => (0,0),Script.blank F)
def collect (c : Scene F) : Script.Track F :=
  (steps c,tab (blank F) (steps c) (fun i => actions (archive c) (mode c) (first c+i)))
def job (q : Request F) : Script.Trial F :=
  (collect q.1.1,q.2.1,refresh q)
def invoke (q : Request F) := Script.run (job q)
def cost (c : Scene F) := ∑ i ∈ range (steps c), (length c (first c+i) + 1)
def labor (q : Request F) := q.2.1.1 * (cost q.1.1+1) + steps q.1.1 + 1

variable {c : Scene F} {m : Mask F} {r : ℕ} {Y : Mem F} {q : Request F}

theorem moved (e : i < q.2.1.1) :
    refresh q (q.2.1.2 i) = altered q (q.2.1.2 i) :=
  scatter_on e (fun _ _ h => congrArg (altered q) h.symm)

theorem interval (e : i < steps c) :
    (collect c).2 i = actions (archive c) (mode c) (first c+i) :=
  tab_in (blank F) (fun i => actions (archive c) (mode c) (first c+i)) e

theorem read (h : i < length c j) :
    place c m r j Y (atTime c j + i) = value c m r j i :=
  scatter_on h (fun _ _ e => congrArg (value c m r j) (Nat.add_left_cancel e).symm)

theorem skip (h : i < atTime c j ∨ atTime c j + length c j ≤ i) :
    place c m r j Y i = Y i :=
  scatter_off (fun _ _ => by omega)

end Patch
end NR15.Flag.Ordered.Bottom.Pass
