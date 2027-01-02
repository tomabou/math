import NR15.Flag.TorchSite
/-! The two actual page types are instances of the same local gauge. -/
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


include R pass

theorem heavy (l : bot₀ < Level.depth x (hub₀).val) :
    Gauge x s E p₀ (Fold.Core R.sound a) hub₀ bot₀ (bot₀+1) (fun _ => bot₀+1) := by
  have h : dst p₀ = bot₀ := last (c:=false) (I:=I) R
  refine ⟨(R.more a).core,Fold.bottom R.sound a,pin R,h,congrArg (· + 1) h,fun _ _ => ancient R,
    cost R,?_,?_⟩
  · intro i _
    rw [drawn R,h,ancient R]
  intro i u
  apply Travel.block R.sound.own R.sums pass (Nat.le_succ _)
  intro k q y
  have r : k = bot₀ := by omega
  subst k
  exact ⟨Fold.in_core.mp (Fold.bottom R.sound a),l,Fold.in_core.mp u⟩

theorem pale :
    Gauge x s E p₁ (Fold.Body R.sound a) hub₀ top₀ bot₀ (Flood.entry R.sound a) := by
  have h : dst p₁ = top₀ := first (c:=true) (I:=I) R
  refine ⟨(R.more a).body,Fold.home R.sound a,pin R,h,last (c:=true) (I:=I) R,
    fun _ m => initial R m,cost R,?_,?_⟩
  · intro i m
    rw [drawn R,h,initial R m]
  intro i m
  by_cases u : i ∈ Fold.Core R.sound a
  · rw [Flood.entry_core u]
    exact Travel.body R.sound.own R.sums pass u
  rw [Flood.entry_side (mem_sdiff.mpr ⟨m,u⟩)]
  exact Travel.side R.sound.own R.sums pass (Fold.in_body.mp m) (mt Fold.in_core.mpr u)

include ws in
theorem pale_view (sample : ∀ Z, φ (E top₀ Z) = Z hub₀)
    (h : i₀ ∈ Fold.Core R.sound a) :
    φ (E bot₀ (W i₀)) = probe x top₀ bot₀ hub₀ (W i₀) :=
  Flood.descend_row (Travel.body R.sound.own R.sums pass (Fold.bottom R.sound a))
    (Flood.old R.sound.own R.sums pass ws h) sample

include ws keys in
theorem pale_bill (sample : ∀ Z, φ (E top₀ Z) = Z hub₀)
    (trial : ∀ i ∈ Fold.Core R.sound a, V (ξ i.val) = φ (E bot₀ (W i)))
    (h : i₀ ∈ Fold.Body R.sound a) :
    bill ((p₁,ξ),V) (ξ i₀.val) = Flood.bonus R.sound a W i₀ := by
  rw [(pale R pass).bill_at keys h,Flood.bonus,debit]
  by_cases k : i₀ ∈ Fold.Core R.sound a
  · rw [ite_eq_right (mt (later R).mp (fun m => (mem_sdiff.mp m).2 k)),
      Flood.main_gate k,Flood.entry_core k,trial _ k,pale_view R pass ws sample k]
  have v := mem_sdiff.mpr ⟨h,k⟩
  rw [ite_eq_left ((later R).mpr v),Flood.side_gate v,
    ((pale (I:=I) R pass).step i₀ h).weight,show axis F i₀ hub₀ = 0 by
      simp [axis,Ne.symm (Flood.away v)],zero_add]

end NR15.Flag.Aux.Torch
