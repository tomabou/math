import NR15.Flag.FoamLines
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Foam
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Root.DNS Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h r o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x} {q : Fold.Slot x}
    {s : Fin N → ℤ} {uid : Fin N → ℕ} {ξ : Mem ℕ}
    {D : Finset (Fin N)} {A : Ids} {d : Bool}
    {ι : Type} {T : ι → ℝ}

variable {U : Fin N → Fin N → F}
    {d₀ : Mix.Shelf} {V : Mix.Reg F N}
    {E : Pullback F N}

variable {e : Station.Stroke F N} {P : Mix.Reg F N} {L₀ : Set (Fin N)}
    {B : ℕ → Station.Node F N} {D₀ : ℕ → Station.Stroke F N}
    {δ : Sluice.Entry F} {b : Ordered.Pale.Batch.Input F} {t₀ : ℤ}

structure Adds (s : Fin N → ℤ) (ξ : Mem ℕ) (L : Set (Fin N))
    (e : Station.Stroke F N) (P : Mix.Reg F N) : Prop where
  side : e.side ≤ P
  enters : ∀ j ∈ e.start.dom, j ∉ L → ∀ c, Beam.want s c j →
    P c (ξ j.val) (e.start.atRow j)

theorem Adds.arrival (v : Adds s ξ L₀ e P)
    (r : (B n).chart.dom = L₀) (h : D₀ n = e) :
    Station.Menu.Moor.incoming s (fun i => ξ i.val) B D₀ n (n+1) ≤ P := by
  subst e
  rintro c j u ⟨t,a,b,g⟩
  obtain rfl : t=n := by omega
  rcases g with w|⟨i,h,m,rfl,d,rfl⟩
  · exact v.side _ _ _ w
  exact v.enters i h (by rwa [← r]) c d

open Ordered.Flood
theorem pale_arrival (W : Fin N → Fin N → F) :
    Adds s ξ (Level.cell x (Fold.bot q) (Fold.hub p q))
      (paleStroke p q E W t₀ δ b ξ)
      (fringeRows x p q s E ξ) := by
  refine ⟨fun _ _ _ h => h.elim,?_⟩
  intro i a u c d
  have y : i ∈ Fold.Body p q \ Fold.Core p q :=
    mem_sdiff.mpr ⟨Fold.in_body.mpr a,fun h => u (Fold.in_core.mp h)⟩
  change fringeRows _ _ _ _ _ _ c _ (E (entry p q i) (startAt p q W i))
  rw [side_gate y,entry_side y]
  exact ⟨_,y,rfl,d,rfl⟩
end NR15.Flag.Aux.Foam
