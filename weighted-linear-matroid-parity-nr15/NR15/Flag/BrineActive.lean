import NR15.Flag.BrineStage
/-! The numerical pivot program agrees with the exact calendar
debit for every old arm and has the predicted band. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Brine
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


variable {w : Request F} (ticket : w.1.1 = (Slip.clear M,a.val,I))
    {shift : ℤ}
local notation "measure₀" => (wageOn N x bot₀ hub₀)
local notation "cap₀" => (Pale.cap x top₀ bot₀ hub₀)
local notation "order₀" => ((w,p₁,shift) : Order F)

include R pass
theorem growth : swing p₁ = wageOn N x top₀ hub₀ - measure₀ := by
  have z₁ := Torch.pale (I:=I) (a:=a) R pass
  rw [swing,z₁.base_eq,z₁.rise_eq]

include ticket
theorem command_eq :
    command w = (w.1.2.1.1,w.1.2.1.2,trial w,measure₀,cap₀) := by
  have g := Torch.pale (I:=I) (a:=a) R pass
  have b : Slip.low w.1.1 = measure₀ := by
    rw [ticket]
    exact g.base_eq
  have c : ceiling w.1.1 = cap₀ := Pale.input_cap R ticket
  unfold command
  rw [b,c]

theorem active :
    (entry order₀).1 =
      Pale.trigger (w.1.2.1.1,w.1.2.1.2,trial w,measure₀,cap₀) shift := by
  have g := Torch.pale (I:=I) (a:=a) R pass
  change (band p₁ shift,frames (command w)) = _
  rw [command_eq R pass ticket,g.band_eq]
  rfl

omit ticket in
theorem phase (k : Function.Injective (fun i : Fin N => w.2.1 i.val))
    (ss : Physical x s bot₀ hub₀ W)
    (sample : ∀ Z, φ (E top₀ Z) = Z hub₀)
    (h : ∀ i ∈ Fold.Core R.sound a, w.2.2.2 (w.2.1 i.val) = φ (E bot₀ (W i))) :
    Beam.Phase (fun i : Fin N => w.2.1 i.val) (Flood.expandAt R.sound a E W shift)
      (Flood.surface x E top₀ hub₀ (Flood.boost R.sound a W) (shift+swing p₁))
      (entry order₀) hub₀ := Torch.pale_phase R pass ss k sample h

end NR15.Flag.Aux.Brine

