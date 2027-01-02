import NR15.Root.Gauges

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Roll
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Booth NR15.Root.Loom NR15.DP NR53.Skew Matrix Module
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {v : ℕ → I → F} {f g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {K : Matrix I I F} {owner : I → I} {ρ : I → ℕ} {G : Finset I} {e : I → ℕ}
    {X D V R : Finset ℕ} {S T Q U : Finset I}
    {J J₁ J₂ : Net.Plan} {B : Block I F} {W : Stages I F} {Y : Sequence I F}

variable {w : Rack I F}

open DNS DNS.Spine
open NR15.Root.Index (Schema device)
variable {v₁ : Seed F} {f₁ : Mem F} {pre : Leads F} {C : Wires.Code F}
    {Δ : Mem F × Grid F} {j₀ k₀ : I}

variable (store₀ : Stored K owner e χ v₁) (token : ∀ i, f₁ (e i) = f i)
  (rd : Reading pre a b w.wire w.pegs w.vec e χ)
  (s : Framed w) (s₁ : Stars K owner) (p₀ : Painted w K f χ price b)

/-- Physical layout before the two masks of the numerical instance are known. -/
abbrev Strip := (ℕ × Cable) × (Mem Bool × Mem ℕ) × Mem ℕ × Mem ℕ

def len (z : Strip) := z.1.1
def wire (z : Strip) := z.1.2
def used (z : Strip) := z.2.1.1
def low (z : Strip) := z.2.1.2
def root (z : Strip) := z.2.2.1
def ptr (z : Strip) := z.2.2.2

abbrev Size := ℕ × ℕ
abbrev Vista := (Size × Size) × (Mem ℕ × Mem ℕ) × Mem Bool × Index.Intervals
def large (y : Vista) := y.1.1
def small (y : Vista) := y.1.2
def rank (y : Vista) := y.2.1.1
def sentry (y : Vista) := y.2.1.2
def close (y : Vista) := y.2.2.1
def intervals (y : Vista) := y.2.2.2

def localSize (y : Vista) (i : ℕ) := if close y i then small y else large y
def entry (y : Vista) (j : ℕ) (d : Bool) := if d then j else sentry y j

structure StripAt (w : Rack I F) (z : Strip) : Prop where
  len : Roll.len z = w.width
  wire : Roll.wire z = w.wire
  used : ∀ i, Roll.used z i = true ↔ i ∈ w.pegs
  low : ∀ i ∈ w.pegs, Roll.low z i = w.first i
  root : ∀ i ∈ w.pegs, Roll.root z i = w.root i
  ptr : ∀ i ∈ w.via, Roll.ptr z i = w.ptr i

structure VistaAt (w : Rack I F) (K : Matrix I I F) (f : I → F) (y : Vista) : Prop where
  large : (Roll.large y).1 = w.width
  small : 0 < (Roll.small y).1 ∧ (Roll.small y).1 ≤ w.width
  ctrl : (Roll.small y).2 ≤ (Roll.large y).2
  inside : ∀ i < (Roll.small y).1, rank y i < (Roll.large y).2 → rank y i < (Roll.small y).2
  frame : ∀ i ∈ w.pegs, w.first i ≤ (localSize y i).1
  clip : ∀ i ∈ w.via, close y i = false
  shade : ∀ j ∈ w.via, rank y j < (Roll.large y).2 ↔ (w.wire (w.ptr j)).2.1 = true
  unity : ∀ j ∈ w.via, rank y j < (Roll.large y).2 → ∀ i ∈ w.pegs,
    w.baseRow K f i (sentry y (rank y j)) = w.baseRow K f i j
  desc : ∀ i < (Roll.large y).2, (intervals y i).1 + (intervals y i).2 ≤ w.width
  reach : ∀ j ∈ w.via, rank y j < (Roll.large y).2 →
    (intervals y (rank y j)).1 ≤ j ∧ j < (intervals y (rank y j)).1 + (intervals y (rank y j)).2

abbrev Lens (F : Type) := Strip × Vista × Mem F × Grid F

def color (z : Strip) (i : ℕ) := (wire z i).2.1
def headDot (x : Lens F) (i : ℕ) := x.2.2.1 (wire x.1 i).1
def bodyLen (z : Strip) (y : Vista) (i : ℕ) :=
  if color z i then (localSize y i).1 else (localSize y i).2

def raw (x : Lens F) (i j : ℕ) :=
  if decide (1 < j) && decide (j < low x.1 i) then
    lineDot x.2.2 (wire x.1 i) (wire x.1 (ptr x.1 j)) else 0

def bodyDot (x : Lens F) (i k : ℕ) := raw x i (entry x.2.1 k (color x.1 i))

end NR15.Root.Roll
