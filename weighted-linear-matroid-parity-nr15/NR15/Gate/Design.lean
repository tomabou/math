import NR15.Gate.Product

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool} {z : ℕ × Mem ℕ}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line

/-- N,Q, blocking parameter, heap height, multiplication base and
width of the small tile. -/
abbrev Spec := (ℕ × ℕ) × (ℕ × ℕ) × ℕ × ℕ
def spec (N Q L h r w : ℕ) : Spec := ((N,Q),(L,h),r,w)
def tall (z : Spec) := z.1.1
def short (z : Spec) := z.1.2
def scale (z : Spec) := z.2.1.1
def height (z : Spec) := z.2.1.2
def radix (z : Spec) := z.2.2.1
def chunk (z : Spec) := z.2.2.2

abbrev Tags := Mem ℕ × Mem ℕ
/-- The extra cut at the upper end is stored too. -/
abbrev Split := ℕ × Mem ℕ
def bar (z : Split) (j : ℕ) := z.2 j

structure Division (b : Board) (z : Split) : Prop where
  bottom : bar z 0 = sources b
  top : bar z z.1 = extent b
  step : ∀ j < z.1, bar z j ≤ bar z (j+1)

theorem Division.mono {d : Split} (v : Division b d) (x : i ≤ j) (y : j ≤ d.1) :
    bar d i ≤ bar d j := by
  induction j with
  | zero => simp [Nat.eq_zero_of_le_zero x]
  | succ j ih =>
    rcases x.eq_or_lt with t|t
    · rw [t]
    exact (ih (Nat.le_of_lt_succ t) (Nat.le_of_succ_le y)).trans (v.step _ y)
theorem Division.low {d : Split} (v : Division b d) (x : i ≤ d.1) : sources b ≤ bar d i :=
  v.bottom.ge.trans (v.mono (Nat.zero_le i) x)
theorem Division.high {d : Split} (v : Division b d) (x : i ≤ d.1) : bar d i ≤ extent b :=
  (v.mono x le_rfl).trans v.top.le

def inks (N : ℕ) (b : Board) (t : Tape) :=
  tab false N fun i => if i < extent b then ink b i else color t (i-extent b)
def conf (u : Spec) (b : Board) : Source.Params :=
  ((height u,scale u),panel b 0 (sources b))
def chips (u : Spec) (d : Split) := (d.1+2)*tall u
def stripe (u : Spec) (d : Split) (j : ℕ) := (min j d.1+1)*tall u

structure Stored (b : Board) (D : Factors F) (a : Tags) : Prop where
  origin : Origin (cols b) (seed a.1)
  stable : Classes (rows b) (cols b) (axis b D) (seed a.1)
  copies : Coarsens (cols b) (family b) (seed a.1)
  tips : ∀ i ∈ cols b, seed a.1 i = i → EndAt (rows b) (axis b D i) (a.2 i)

structure Design (u : Spec) (b : Board) (D : Factors F) (t : Tape)
    (d : Split) (a : Tags) : Prop where
  shape : Fit (tall u) (short u) b
  legal : Legal b D
  saved : Stored b D a
  okay : Ready b D t
  small : extent b + size t ≤ tall u
  groups : Division b d
  pos : 0 < scale u
  heap : chips u d < 2^height u

variable {u : Spec} {d : Split} {a : Tags}
def colorAt (u : Spec) (b : Board) (t : Tape) := inks (tall u) b t

namespace Design
variable (p : Design u b D t d a)
include p
theorem low (h : i ∈ rows b) : i < tall u :=
  (row.mp h).1.trans_le p.shape.bound

theorem ink_at (h : i ∈ rows b) : colorAt u b t i = ink b i := by
  rw [colorAt,inks,tab_in _ _ (p.low h),ite_eq_left (row.mp h).1]

theorem pure (h : i ∈ cols b) :
    Only (rows b) (hue b) (axis b D i) (colorAt u b t i) := by
  rw [p.ink_at (sub b h)]
  exact ⟨fun _ v => (axis_mem v).1,p.legal.pure _ h⟩
end Design

end NR15.Gate
