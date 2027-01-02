import NR15.Gate.Law

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j p q r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}

variable {D' : Factors F}

/-- A candidate may still contain unreachable positions. The tests of
reachability only read already settled rows. -/
inductive Reached (b : Board) (D : Factors F) : ℕ → Prop where
  | source {i : ℕ} (h : i ∈ rows b) (l : i < sources b) : Reached b D i
  | step {i j : ℕ} (a : Reached b D i) (v : j ∈ cols b) (z : axis b D j i ≠ 0) : Reached b D j

def keep (c : Board) (m : Mem Bool) := board (extent c) (sources c) m c.2.2
def Settled (b : Board) (D : Factors F) (m : Mem Bool) :=
  ∀ i, m i = true ↔ Reached b D i

/-- The cells B below are logical columns just before projection,
including the unit substitutions. The coefficient Y i k on a pivot k
is addressed directly by its original position. -/
structure Moves (b : Board) (D : Factors F) (c : Board) (D' : Factors F)
    (a d : Col F) (P E : Finset ℕ) (B Y : Columns F) : Prop where
  sub : rows c ⊆ rows b \ P
  cut : sources c = sources b
  output : ∀ i ∈ rows c, hue c i = hue b i
  input : ∀ i ∈ cols c, i ∉ E → ink c i = ink b i
  copies : ∀ i ∈ cols c, ∀ j ∈ cols c, family c i = family c j ↔ family b i = family b j
  consistent : ∀ i ∈ cols c, ∀ j ∈ cols c, family c i = family c j →
    ink c i = ink c j ∧ (i ∈ E ↔ j ∈ E)
  switched : Switch (rows b) (cols b) (axis b D) B (family b) P E
  openB : DP.Open (rows b) (cols b) B
  bestB : Best (rows b) (Pair (cols b) B a d) P
  project : ∀ i, Reached c D' i → Project (cols b) B a d P i (Y i)
  values : ∀ j ∈ cols c, ∀ i ∈ rows c, i < j → axis c D' j i = act P i (Y i) (B j)
  monochrome : ∀ j ∈ cols c, ∀ i ∈ rows c, axis c D' j i ≠ 0 → hue c i ≠ ink c j
  same : ∀ i ∈ cols c, ∀ j ∈ cols c, family c i = family c j →
    ∀ k ∈ rows c, axis c D' i k = axis c D' j k

/-- If there was no success the retained table is an induced live
subtable. No column switches in this case. -/
structure Shrinks (b : Board) (D : Factors F) (c : Board) (D' : Factors F) : Prop where
  sub : rows c ⊆ rows b
  cut : sources c = sources b
  live : Legal c D'
  output : ∀ i ∈ rows c, hue c i = hue b i
  input : ∀ i ∈ cols c, ink c i = ink b i
  copies : ∀ i ∈ cols c, ∀ j ∈ cols c, family c i = family c j ↔ family b i = family b j
  values : ∀ j ∈ cols c, ∀ i ∈ rows c, axis c D' j i = axis b D j i

/-- Appended transits are new families. The existing live positions
and their linear order stay in place, with holes allowed. -/
structure Adds (b : Board) (D : Factors F) (c : Board) (D' : Factors F) : Prop where
  sub : rows b ⊆ rows c
  cut : sources c = sources b
  low : ∀ i ∈ rows c, i < extent b → i ∈ rows b
  extent_le : extent b ≤ extent c
  sources_le : sources b ≤ extent b
  live : Legal c D'
  output : ∀ i ∈ rows b, hue c i = hue b i
  input : ∀ i ∈ cols b, ink c i = ink b i
  copies : ∀ i ∈ cols b, ∀ j ∈ cols b, family c i = family c j ↔ family b i = family b j
  fresh : ∀ i ∈ cols b, ∀ j ∈ cols c, j ∉ cols b → family c i ≠ family c j
  values : ∀ j ∈ cols b, ∀ i ∈ rows b, axis c D' j i = axis b D j i


end NR15.Gate
