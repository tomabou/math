import NR15.Flag.OrderedFocus

/-! Simultaneous shortening on all nonexceptional arms. The new
principal columns are their arms or two-term corrections. -/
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
    {paint : J → ℤ} {b : Choice o}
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

variable {good : J → Prop}

def marked (pos : J → B) (good : J → Prop) (u : B) : Prop :=
  ∃ j, pos j = u ∧ good j

def shorten (w : B → N → F) (pos : J → B) (good : J → Prop) (cols : J → N → F)
    (u : B) :=
  if p : marked pos good u then cols (Exists.choose p) else w u

theorem shorten_keep (e : Function.Injective pos) (d : good i) :
    shorten w pos good cols (pos i) = cols i := by
  unfold shorten
  split
  next p => exact congrArg cols (e (Exists.choose_spec p).1)
  next p => exact (p ⟨i,rfl,d⟩).elim

theorem shorten_drop {u : B} (d : ¬marked pos good u) :
    shorten w pos good cols u = w u := by
  simp [shorten,d]

namespace Focused
variable (h : Focused l order trial slot ord src w rank pos side)
include h

theorem keep [Finite B] (q : ∀ i, good i → Simple l order (V (paint i)) i (cols i)) :
    Trace F ord trial src (shorten w pos good cols) rank := by
  apply h.main.replace
  intro u
  unfold shorten
  split
  next p =>
    obtain ⟨a,b⟩ := Exists.choose_spec p
    have t := h.simplify (q _ b)
    dsimp only at t
    rw [a] at t
    exact t
  exact ⟨1,one_ne_zero,by simp⟩

end Focused

theorem shorten_color (q : ∀ i, good i → Simple l order (V (paint i)) i (cols i))
    (g : ∀ u, mono s (w u)) (u : B) : mono s (shorten w pos good cols u) := by
  unfold shorten
  split
  next p => exact ⟨_,(shaded_iff.mp (q _ (Exists.choose_spec p).2).placed).2⟩
  exact g _

variable [Fintype B] [Fintype J]

def shaded_rows (w : B → N → F) (E : Set N) :=
  univ.filter (fun i => w i ∈ zone F E)

theorem rows_count (f : LinearIndependent F w) (E : Set N) :
    #(shaded_rows w E) ≤ count E := by
  let S := shaded_rows w E
  let x := fun i : ↥S => (⟨w i.val,(mem_filter.mp i.prop).2⟩ : zone F E)
  have free : LinearIndependent F x := by
    apply LinearIndependent.of_comp (zone F E).subtype
    exact f.comp _ Subtype.val_injective
  have k := free.fintype_card_le_finrank.trans (zone_bound F E)
  rwa [Fintype.card_coe] at k

end NR15.Flag.Ordered

