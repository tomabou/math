import NR15.Flag.TorchPhase
/-! The uncompressed page has the same output event as a
single heavy calendar edge. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Torch
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands Finset Module
open NR15.Run NR15.Tier NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

open NR15.Flag.Ordered Ordered.Pale
open Fold.Wave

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


include R r₀ at₀

theorem here : i₀ ∈ Fold.Core R.sound a ↔ J.ofAxis i₀ = k₀ := by
  rw [Fold.in_core,← at₀]
  exact r₀.calendar.slice.agrees r₀.positive.le

theorem alive : bot₀ < Level.depth x (hub₀).val := by
  rw [← at₀]
  exact r₀.positive

include sample link in
theorem heavy_view {Z : Fin N → F} (h : Z ∈ zone F (grove J k₀)) :
    φ (E (bot₀+1) Z) = Shadow.raw z k₀ Z := by
  rw [← Flood.raw_one r₀ h]
  exact Flood.descend_row
    (Flood.travel_one r₀ link (J.own _))
    (fun _ u => Flood.travel_one r₀ link (zone_iff.mp h _ u))
    (fun Z => by rw [sample,at₀])

include sample link trial keys w₀ pass in
theorem heavy_bill (w : J.ofAxis i₀ = k₀) :
    bill ((p₀,ξ),V) (ξ i₀.val) = Flood.fare z k₀ W i₀ := by
  have b := (here R r₀ at₀).mpr w
  have h := (Flood.sample r₀ w₀ w).here
  have n : fresh p₀ i₀.val = false := rfl
  rw [(heavy R pass (alive R r₀ at₀)).bill_at keys b,n,trial _ b,heavy_view R r₀ at₀ link sample h,
    Flood.fare_one r₀ w₀ w,debit,Flood.raw_one r₀ h,at₀]
  simp only [Bool.false_eq_true,↓reduceIte]

include sample link trial keys w₀ pass in
theorem heavy_phase :
    Beam.Phase (fun i : Fin N => ξ i.val) (Flood.beforeAt x E bot₀ pin₀ W l₀)
      (Flood.surface x E bot₀ pin₀ (Flood.pump z k₀ W) (l₀+swing p₀))
      event₀ pin₀ := by
  have z₁ := heavy (I:=I) R pass (alive R r₀ at₀)
  have pay : wageOn N x bot₀ pin₀ = pr₀ pin₀ :=
    r₀.calendar.slice.price r₀.positive.le R.sums R.sound.own
  have d₁ : swing p₀ = ((h₀ pin₀).1 : ℤ) := by
    rw [swing,z₁.base_eq,z₁.rise_eq,← at₀,Flood.early_one r₀ (J.own _),pay,upper_price]
    omega
  rw [d₁]
  refine Flood.paid_phase r₀ w₀ link ?_ ?_
    (fun _ h => heavy_bill R pass keys r₀ at₀ w₀ link sample trial h)
    (fun _ h => z₁.bill_off keys (mt (here R r₀ at₀).mp h))
  · exact (z₁.band_eq _).trans (by
      rw [← at₀,Flood.early_one r₀ (J.own _),Flood.cap_one r₀])
  exact congrArg ξ (z₁.center.trans (congrArg Fin.val at₀.symm))

end NR15.Flag.Aux.Torch
