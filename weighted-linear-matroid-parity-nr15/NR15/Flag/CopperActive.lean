import NR15.Flag.CopperDone
/-! The event sent to replay equals the event certified by the
heavy retirement theorem. The accumulated offset increases by exactly
the current height. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Copper
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands Finset Module
open NR15.Run NR15.Tier NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

open NR15.Flag.Ordered Ordered.Pale
open Fold.Wave Torch

open NR53.Skew NR53.Skew.Hubs
variable {x : Cabinet F} {s : Fin N → ℤ} {E : Pullback F N}
    {u v : ℕ} {j₀ i₀ : Fin N} {P : Page F} {S : Finset (Fin N)}
    {α : Fin N → ℕ} {ξ : Mem ℕ} {V : Mem F} {φ : Dual F (Fin N → F)}

open NR15.Root
variable {K : Type} {τ : Reprice.Task K N} {f : Fin m → K} {A : Matrix (Fin N) (Fin N) F}
    {pay : Fin m → ℤ} {Y : Publication F N (Fin m)}
    {M : Fold.Panel F} {a : Fold.Slot x} {I : Ids}
    (R : Profile M x τ f)

variable {B : Wedge.Form F (Fin N → F)} (pass : Pale.Walk x A τ f pay s Y B E)
    {W : Fin N → Fin N → F} (ws : Physical x s (Fold.bot a) (Fold.hub R.sound a) W)
    (keys : Function.Injective (fun i : Fin N => ξ i.val))

local notation "hub₀" => (Fold.hub (Profile.sound R) a)
local notation "bot₀" => (Fold.bot a)
local notation "top₀" => (Fold.top a)
local notation "p₀" => (paper M a I false)
local notation "p₁" => (paper M a I true)

open NR53.Wedge NR53.Wedge.Recover NR53.Phys.Drain
variable {U H : Type} [Fintype U] {D : Skew.Family F (Fin N) U} {J : Hubs D H}
    {pr₀ : Fin N → ℤ} {h₀ : Fin N → Pile F} {P₀ : H → FamilyOut F (Fin N)}
    {z : Layer J pr₀ s h₀ P₀} {q : z.Tops → Tagged F (Fin N) (Fin m)}
    {k₀ : H} {T₀ : Set H} {d : ChildrenAt z k₀ → Ledger F N (Fin m)}
    (r₀ : Scene x A τ f pay Y (Fold.bot a) T₀ z q k₀ d)
    (at₀ : J.hub k₀ = Fold.hub R.sound a)
    (w₀ : ∀ b : ChildrenAt z k₀, Physical x s (Fold.bot a+1) (z.hubs.hub b.val) W)
    (link : E (Fold.bot a) = (E (Fold.bot a+1)).comp (Shadow.back z))
    (sample : ∀ Z, φ (E (Fold.bot a) Z) = Z (Fold.hub R.sound a))
    (trial : ∀ i ∈ Fold.Core R.sound a, V (ξ i.val) = φ (E (Fold.bot a+1) (W i)))
    {l₀ : ℤ} {y₀ : ℕ} {f₀ : Pair F}

local notation "event₀" => (issue (((p₀,ξ),V),l₀,y₀,f₀))
local notation "pin₀" => (J.hub k₀)



open Ordered.TF Bundle NR15.Root.Flag
variable {b : ChildrenAt z k₀} {v : ChildrenAt z k₀ → ℕ} {j loc : Cells d → ℕ}
    {α₁ : ChildrenAt z k₀ → ℕ} {tag : Fin m → ℕ}
    {desk₀ : Bench F} {y : Reply F} (a₀ : Setup d b v j loc α₁ tag desk₀)
    [Nonempty (Wing d b)]
local notation "order₀" => ((desk₀,p₀,ξ,l₀,y₀) : Order F)
local notation "entry₀" => (entry (order₀,y))
local notation "price₀" => (Drain.before J pr₀ h₀)
local notation "duration₀" => (Prod.fst (h₀ pin₀) : ℕ)
local notation "costs₀" => (price₀ pin₀,price₀ (z.hubs.hub b.val),pr₀ pin₀+duration₀)
local notation "task₀" => (Bundle.delivery (Prod.fst (Prod.fst y)) (Prod.fst (Prod.fst (Prod.snd (Prod.snd desk₀)))) duration₀)


include R r₀ at₀ pass
theorem growth : swing p₀ = (duration₀ : ℤ) := by
  have z₁ := Torch.heavy (I:=I) R pass (Torch.alive R r₀ at₀)
  have w : wageOn N x bot₀ pin₀ = pr₀ pin₀ :=
    r₀.calendar.slice.price r₀.positive.le R.sums R.sound.own
  rw [swing,z₁.base_eq,z₁.rise_eq,← at₀,Flood.early_one r₀ (J.own _),w,upper_price]
  omega

include a₀ in
theorem active :
    entry₀.1 = Core.View.trigger (task₀,costs₀,y.1.2,y₀) l₀ := by
  have g := Torch.heavy (I:=I) R pass (Torch.alive R r₀ at₀)
  unfold entry
  rw [command_eq a₀]
  change (band p₀ l₀,frames ((y.1.1,desk₀.2.2.1.1,duration₀),costs₀,y.1.2,y₀)) = _
  rw [g.band_eq,← at₀,Flood.early_one r₀ (J.own _),Flood.cap_one r₀]
  rfl

include keys link sample w₀ in
theorem phase (h : ∀ i ∈ Fold.Core R.sound a,
    desk₀.2.1.2.2.1 (ξ i.val) = φ (E (Fold.bot a+1) (W i))) :
    Beam.Phase (fun i : Fin N => ξ i.val) (Flood.beforeAt x E bot₀ pin₀ W l₀)
      (Flood.surface x E bot₀ pin₀ (Flood.pump z k₀ W) (l₀+swing p₀))
      entry₀ pin₀ := Torch.heavy_phase R pass keys r₀ at₀ w₀ link sample h

end NR15.Flag.Aux.Copper

