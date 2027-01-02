import NR15.Flag.OrderedFocus
import NR15.Flag.OrderedAlter

/-! A correction used by a concrete local solver can be arbitrary.
It suffices that its own heavy coordinate vanishes, it is visible
before the first successful row of that arm, and that the resulting
corrected arm agrees with that row up to earlier columns. -/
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


structure Adjustment (l : Legs A start hub o stem v arm) (i : J)
    (U : Submodule F (N → F)) (w : N → F) (x : N → F) (b : F) : Prop where
  active : b ≠ 0
  clear : l.read i x = 0
  visible : x ∉ U
  works : Leads U w (arm i + b • x)

namespace Focused
variable (h : Focused l order trial slot ord src w rank pos side)
include h

theorem grows (t : order i < order j) : P i ≤ P j :=
  span_mono (Set.image_mono fun _ a => lt_trans (h.sorted t) a)

theorem witnesses
    (d : Adjustment l i (P i) (w (pos i)) x b₁)
    (s : Simple l order U i y) :
    ∃ k b, Anchor A start hub o stem v arm order i k b ∧ Leads (P i) x (arm k) := by
  have g := d.works.flip.trans (h.simplify s)
  rcases s.shape with rfl|⟨k,b,q,rfl⟩
  · exact (d.visible (g.bare _ (h.clear i) (l.self i) d.clear d.active)).elim
  exact ⟨_,_,q,g.affine _ (h.clear i) (l.self i) d.clear
    (l.one (order:=order) q.old.old) d.active q.nonzero⟩

end Focused
end NR15.Flag.Ordered

