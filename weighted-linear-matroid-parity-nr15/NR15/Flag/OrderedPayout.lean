import NR15.Flag.OrderedDirect

/-! A finite switch sequence of nonzero changes determines a
valuation interval around every arm it passes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Wedge NR53.Skew Module NR15.Tier.Tree Finset
open scoped Classical
variable {F N C H J : Type} [Field F] [DecidableEq N] [Fintype N] [Fintype C] [Fintype H]
  {o : C → H} {stem : H → N} {v : C → N → F}
  {start : Dual F (N → F)} {hub : N} {arm : J → N → F}
  {A : Wedge.Form F (N → F)} {U W : Submodule F (N → F)}
  {i j k : J} {x y z : N → F} {b : F} {p : H} {order : J → ℕ}
open Pf.Tag.Setting NR53.Wedge.Recover NR15.Root.Tags
variable {s : N → ℤ} {r t u : ℤ} {Y : Channel F N} {a : Choice o}

variable {E G L : Set N}
open Submodule

variable {l : Legs A start hub o stem v arm}
    {paint : J → ℤ} {a₁ : Choice o}
local notation "V" => fun r => zone F (shaded E s r)
local notation "D" => special l order

open NR15.Tier
variable {I K : Type} [LinearOrder K] {trial : I → N → F}
  {key : I → K} {slot : J → Choice o → I} {cols : J → N → F} {B : Type} {w : B → N → F} {src : B → I} {rank : B → ℕ} {ord : I → I → Prop}
  {pos : J → B} {side : J → Choice o}
local notation "T" => fun (a : Choice o) i => Heavy.update A start hub (used stem v a) (arm i)
local notation "R" => fun (a : Choice o) => Heavy.slope A start hub (used stem v a)

local notation "Q" => gate A start hub o stem v arm order
local notation "P" => fun i => high F w rank (pos i)

variable {b₁ b₂ : F}

namespace Tape
variable (r₀ : Tape l order w rank pos)
  (h : Focused l order trial slot ord src w rank pos side)
  (settle : ∀ i < r₀.n, Settles l w rank pos (r₀.index i))
  (quiet : ∀ i, i+1 < r₀.n → l.read (r₀.index (i+1)) (r₀.correction i) = 0)
include h settle quiet

def run : Run o stem v start hub arm A where
  n := r₀.n
  source := r₀.index
  before := fun i => high F w rank (pos (r₀.index i))
  correction := r₀.correction
  coeff := r₀.coeff
  active := fun i m => (r₀.step i m).active
  independent := fun i m => (r₀.step i m).visible
  fresh := by
    intro i m
    have a := (r₀.step i m).clear
    simpa only [Set.insert_eq_of_mem (Set.mem_singleton _)] using h.other a a
  last := fun i m => Focused.finished (r₀.step i m) (settle i m)
  between := fun i m => h.later (r₀.step i (by omega)) (r₀.sorted i m)
  unused := fun i m => h.other (quiet i m) (r₀.step _ m).clear
  changes := by
    intro i m t g
    by_cases e : t = 0
    · apply (r₀.step _ m).visible
      simpa [e] using g
    exact r₀.changed _ m ⟨_,e,g⟩

theorem paying_all
    (inj : Function.Injective order)
    {j L : ℕ} (b : j < r₀.n)
    (d : order (r₀.index (j-1)) < order i)
    (a : order i ≤ order (r₀.index j))
    (x : L + 2 ≤ j+1) (y : L + 1 + j ≤ r₀.n) :
    Nonempty ((h.head i).Enclosed L) := by
  refine ⟨⟨r₀.run h settle quiet,j,b,h.later (r₀.step _ (by omega)) d,?_,x,y⟩⟩
  change P i ≤ advance (P (r₀.index j)) _ _ _
  apply Pf.Tag.Setting.first
  rcases a.eq_or_lt with e|t
  · rw [inj e]
  exact h.grows t

end Tape
end NR15.Flag.Ordered

