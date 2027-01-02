import NR15.Flag.BeamFlood
import NR15.Flag.FloodBoost
/-! Every white entrant remains dormant until the compressed
pale stage. Its initial real vector is an original axis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}


open NR53.Phys.Bands NR15.Tier
variable {M : Fold.Panel F} {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {j : Fin N} [DecidableEq F]



open Shadow
variable {Q₀ : Set (Fin N)} {W : Fin N → Fin N → F}
    {Z : Fin N → F} {t : ℕ}
    {a : Fold.Slot x} {b₀ : Level.Sound N x}
    {V : Type} [AddCommGroup V] [Module F V]
    {B : Wedge.Form F V} {E : ℕ → (Fin N → F) →ₗ[F] V}
    (o : Level.Own x N) (sum : ∀ i : Fin N, Pile.Sums i.val (x.2 i.val))
    (walk : Pale.Walk x A τ f pay s Y B E)

namespace Flood
open Pale

local notation "top₀" => (Fold.top a)
local notation "bot₀" => (Fold.bot a)
local notation "hub₀" => (Fold.hub b₀ a)
local notation "base₀" => (Level.cell x bot₀ hub₀)
local notation "all₀" => (Level.cell x top₀ hub₀)
local notation "ink₀" => (W hub₀)
variable (ws : Physical x s (Fold.bot a) (Fold.hub b₀ a) W)
    (m : i ∈ Fold.Body b₀ a)



open NR15.Flag.Aux.Beam
variable {E₀ : Pullback F N} {uid : Fin N → ℕ} {e : Aux.Sluice.Entry F}
    {t₀ : ℤ}

def expandAt (b : Level.Sound N x) (a : Fold.Slot x) (E : Pullback F N)
    (W : Fin N → Fin N → F) (t : ℤ) : Surface F N :=
  ⟨Level.cell x (Fold.top a) (Fold.hub b a),fun i => early b a i + t,
    fun i => E (entry b a i) (startAt b a W i)⟩

local notation "opened₀" => (expandAt b₀ a E₀ W t₀)
local notation "ended₀" => (surface x E₀ top₀ hub₀ (boost b₀ a W)
  (t₀+(wageOn N x top₀ hub₀-wageOn N x bot₀ hub₀)))
local notation "lower₀" => (wageOn N x bot₀ hub₀)

theorem enrich : (surface x E₀ bot₀ hub₀ W t₀).Agrees opened₀ := by
  refine ⟨fun i e => Fold.persists (Fold.in_core.mpr e) le_rfl (Fold.depth b₀ a),?_⟩
  intro i h
  have q : i ∈ Fold.Core b₀ a := Fold.in_core.mpr h
  simp only [expandAt,surface,early_eq q,main_gate q,entry_core q,Function.comp_apply,and_self]

variable {B₀ : Wedge.Form F (Fin N → F)} (w₀ : Pale.Walk x A τ f pay s Y B₀ E₀)

include o sum ws w₀
theorem pale_phase
    (bounds : e.1.1 = (lower₀ + t₀,cap x top₀ bot₀ hub₀ + t₀)) (tip : e.2.1 = uid hub₀)
    (coef : ∀ i ∈ Fold.Body b₀ a, e.2.2.2 (uid i) = bonus b₀ a W i)
    (off : ∀ i ∉ Fold.Body b₀ a, e.2.2.2 (uid i) = 0) :
    Aux.Beam.Phase uid opened₀ ended₀ e hub₀ := by
  refine ⟨rfl,Fold.in_body.mp (Fold.home b₀ a),tip,?_,
    fun i h => off i (mt Fold.in_body.mp h),?_,?_,?_⟩
  · rw [coef _ (Fold.home b₀ a),bonus,ite_eq_left rfl]
  · intro i h y
    have m := Fold.in_body.mpr h
    have z := basis ws m
    have l := (law o sum w₀ ws m i (fun h => by
      have k := z.grade.exact i
      simp [h,axis] at k)).rate y
    change wageOn N x top₀ i + _ = early b₀ a i + t₀
    unfold early
    omega
  · intro i h b
    have m := Fold.in_body.mpr h
    rw [coef i m] at b
    obtain ⟨_,v,q⟩ := paid_early o sum w₀ ws m b
    change e.1.1.1 ≤ early b₀ a i + t₀ ∧ early b₀ a i + t₀ ≤ e.1.1.2
    rw [bounds]
    exact ⟨by dsimp;omega,by dsimp;omega⟩
  intro i h
  have m := Fold.in_body.mpr h
  change E₀ top₀ (boost b₀ a W i) =
    E₀ (entry b₀ a i) (startAt b₀ a W i) - e.2.2.2 (uid i) •
      E₀ (entry b₀ a hub₀) (startAt b₀ a W hub₀)
  rw [coef i m,entry_core (Fold.bottom b₀ a),main_gate (Fold.bottom b₀ a)]
  exact pay_value o sum w₀ ws m

end Flood
end NR15.Flag.Ordered

