import NR15.Flag.TorchStatic
import NR15.Flag.TorchCash
/-! Forward event, one fixed interface for both physical phases. -/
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


abbrev Pair (F : Type) := Rotor.Frame F × Rotor.Frame F
abbrev Issue (F : Type) := Input F × ℤ × ℕ × Pair F

def issue (t : Issue F) : Sluice.Entry F :=
  ((band t.1.1.1 t.2.1,t.2.2.2),t.1.1.2 (pivot t.1.1.1),t.2.2.1,bill t.1)

theorem fixed_band {X : Type} {q : X → Page F} {k₀ : X → ℤ}
    (g : Fixed F q) (u : Fixed F k₀) :
    Fixed F (fun i => band (q i) (k₀ i)) := by
  have p := fixed_base g
  have r := fixed_rise g
  exact ((p.plus u).pair (((r.plus r).minus p).plus u)).congr
    (fun i => by simp only [Function.comp_apply,band,two_mul])

theorem paid_issue {t : ι → Issue F} (b : Budget T)
    (u : ∀ i, ((seats (t i).1.1.1).1:ℝ) ≤ T i) :
    Paid F t (issue ∘ t) T := by
  have j : Fixed F (fun y : Issue F => y.1.1.2 (pivot y.1.1.1)) := by circuit
  have v := (Fixed.var (F:=F)).paid t b
  have h : Fixed F (fun y : Issue F => band y.1.1.1 y.2.1) :=
    fixed_band Fixed.var.fst.fst.fst Fixed.var.snd.fst
  exact ((h.paid _ b).pair v.snd.snd.snd).pair
    ((j.paid _ b).pair (v.snd.snd.fst.pair (v.fst.seq (paid_bill b u))))

variable {l₀ : ℤ} {y₀ : ℕ} {f₀ : Pair F}
local notation "event₁" => (issue (((p₁,ξ),V),l₀,y₀,f₀))

include R pass ws keys in
theorem pale_phase (sample : ∀ Z, φ (E top₀ Z) = Z hub₀)
    (trial : ∀ i ∈ Fold.Core R.sound a, V (ξ i.val) = φ (E bot₀ (W i))) :
    Beam.Phase (fun i : Fin N => ξ i.val) (Flood.expandAt R.sound a E W l₀)
      (Flood.surface x E top₀ hub₀ (Flood.boost R.sound a W) (l₀+swing p₁))
      event₁ hub₀ := by
  have z := pale (I:=I) (a:=a) R pass
  rw [swing,z.base_eq,z.rise_eq]
  exact Flood.pale_phase R.sound.own R.sums ws pass (z.band_eq _)
    (congrArg ξ z.center) (fun _ h => pale_bill R pass ws keys sample trial h)
    (fun _ h => z.bill_off keys h)

end NR15.Flag.Aux.Torch
