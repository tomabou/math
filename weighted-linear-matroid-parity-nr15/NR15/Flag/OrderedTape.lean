import NR15.Flag.OrderedAdjust

/-! Extracting an auxiliary arm sequence from the visible changes
of the actual solver. No search for the auxiliary arms is needed.
Their sole use is to prove the valuation lower bounds. -/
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


structure Tape (l : Legs A start hub o stem v arm) (order : J → ℕ)
    (w : B → N → F) (rank : B → ℕ) (pos : J → B) where
  n : ℕ
  index : ℕ → J
  correction : ℕ → N → F
  coeff : ℕ → F
  step : ∀ i < n, Adjustment l (index i) (high F w rank (pos (index i)))
    (w (pos (index i))) (correction i) (coeff i)
  sorted : ∀ i, i+1 < n → order (index i) < order (index (i+1))
  changed : ∀ i, i+1 < n → ¬ Leads (high F w rank (pos (index (i+1))))
    (correction (i+1)) (correction i)

namespace Tape
variable (r₀ : Tape l order w rank pos)
  (h : Focused l order trial slot ord src w rank pos side)
  (c : Certified l s E G paint)
  (ok : ∀ i < r₀.n, ordinary l order s E paint (r₀.index i))
include h c ok

theorem anchor (u : ℕ) :
    ∃ k b, u < r₀.n →
      Anchor A start hub o stem v arm order (r₀.index u) k b ∧
      Leads (P (r₀.index u)) (r₀.correction u) (arm k) := by
  by_cases m : u < r₀.n
  · obtain ⟨x,q⟩ := c.one (ok u m)
    obtain ⟨k,b,a⟩ := h.witnesses (r₀.step u m) q
    exact ⟨k,b,fun _ => a⟩
  exact ⟨r₀.index u,0,fun t => (m t).elim⟩

theorem shifts :
    ∃ r : Changes A start hub o stem v arm order, r.n = r₀.n ∧ r.atArm = r₀.index := by
  choose k b q using r₀.anchor h c ok
  refine ⟨⟨r₀.n,r₀.index,k,b,fun i m => (q i m).1,r₀.sorted,?_⟩,rfl,rfl⟩
  intro i m eq
  have f := (q i (by omega)).2.extend (h.grows (r₀.sorted i m))
  rw [eq] at f
  exact r₀.changed _ m ((q _ m).2.trans f.flip)

theorem paying
    (inj : Function.Injective order)
    {j L : ℕ} (b : j < r₀.n)
    (d : order (r₀.index (j-1)) < order i)
    (a : order i ≤ order (r₀.index j))
    (x : L + 2 ≤ j+1) (y : L + 1 + j ≤ r₀.n) :
    Nonempty ((Q i).Enclosed L) := by
  obtain ⟨r,g,t⟩ := r₀.shifts h c ok
  rw [← g] at b y
  rw [← t] at d a
  exact ⟨r.enclose inj l b d a x y⟩

end Tape
end NR15.Flag.Ordered

