import NR15.Flag.OrderedPrice
import NR15.Flag.GateClearStep

/-! A level-one hit is valid throughout an interval of active
comparisons with neither endpoint price. Zero coefficients in
its interior need no adjustment certificate. -/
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

variable (h : Focused l order trial slot ord src w rank pos side)
  (c : Certified l s E G paint)
  (f : Adjustment l i (high F w rank (pos i)) (w (pos i)) x b₁)
  (d : Settles l w rank pos i)
  (leg : Coordinate l)
local notation "M" => advance (P i) (arm i) b₁ x


namespace Focused
include h c f d leg in
theorem middle [Finite B] (mono_t : ∀ t, mono s (trial t))
    (p : Wedge.Priced 0 s 0 (-t) start start) (a : paint i ≠ t) (b : paint i ≠ s hub) :
    (h.head i).Light := by
  obtain ⟨m,n,r⟩ := ((h.classify c f d leg mono_t p).resolve_left a).resolve_left b
  exact ⟨m,n,r⟩

include h
theorem nonsmaller (inj : Function.Injective order) (t : order i ≤ order j) :
    P i ≤ P j := by
  rcases t.eq_or_lt with e|t
  · rw [inj e]
  exact h.grows t

theorem bridge (inj : Function.Injective order)
    (m : (h.head i).Light) (n : (h.head k).Light)
    (u : order i ≤ order j) (v : order j ≤ order k) :
    (h.head j).Valid 1 := by
  right
  exact ⟨rfl,h.nonsmaller inj u m.invisible,m.quiet,
    fun l t => n.old l (prior_mono v t)⟩

end Focused
end NR15.Flag.Ordered

