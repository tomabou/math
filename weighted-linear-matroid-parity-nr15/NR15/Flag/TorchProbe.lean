import NR15.Flag.BeamFlood
import NR15.Flag.BeamPale
import NR15.Flag.TideDual
/-! One compressed dual update, including the single-layer case. -/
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
variable {M : Fold.Panel F} {m : ℕ} {Y : Publication F N L}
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
open NR15.Flag.Aux TF
variable [Fintype U] [Fintype L]
    {d : ChildrenAt z k → Ledger F N L}
    (r : Scene x A τ f pay Y g T z q k d)
    (ws : ∀ b : ChildrenAt z k, Physical x s (g+1) (z.hubs.hub b.val) W)
    {X : ∀ b, Fin (d b).n → Fin N → F}
    (arms : ∀ b : ChildrenAt z k, Under x (g+1) (z.hubs.hub b.val) s (d b) (X b))

local notation "pin₀" => (R.hub k)
local notation "step₀" => (Drain.before R p h)
local notation "left₀" => (step₀ pin₀)
local notation "right₀" => (p pin₀ + ((Prod.fst (h pin₀) : ℕ) : ℤ))



open Pale Fold.Wave
variable {E₀ : Pullback F N} {φ : Dual F (Fin N → F)}

include r
theorem travel_one (link : E₀ g = (E₀ (g+1)).comp (back z))
    (u : R.ofAxis i = k) :
    Travel x s E₀ g (g+1) pin₀ i :=
  Travel.step r.own r.sums r.calendar link r.positive
    ((r.calendar.slice.agrees r.positive.le).mpr u)

theorem early_one (u : R.ofAxis i = k) :
    wageOn N x (g+1) i = step₀ i := by
  have m := (r.calendar.slice.agrees r.positive.le).mpr u
  exact r.calendar.outer.price (r.calendar.below r.positive _ u) r.sums r.own

theorem cap_one : cap x g (g+1) pin₀ = right₀ := by
  have m : wageOn N x g pin₀ = p pin₀ :=
    r.calendar.slice.price r.positive.le r.sums r.own
  rw [cap,m,early_one r (R.own _),upper_price]
  omega

theorem raw_one (u : Z ∈ zone F (grove R k)) :
    probe x g (g+1) pin₀ Z = raw z k Z := by
  apply Probe.restricted
  intro i hi
  have a : R.ofAxis i = k := zone_iff.mp u _ hi
  have b := r.calendar.below r.positive _ a
  have f : flow x i.val g (g+1) = z.coeff i := by
    rw [flow_step r.sums b,flow,sub_self,zero_add,r.calendar.slice.coeff r.calendar.data z b]
  have y : Wedge.home R i = pin₀ := congrArg R.hub a
  rw [atPos,f,Shadow.raw,LinearMap.comp_apply,z.shear.entry,y]
  by_cases c : i = pin₀
  · have h : z.coeff i = 0 := (y.trans c.symm) ▸ z.shear.pinned i
    rw [h]
    simp [coord,c,axis]
  simp [coord,axis,Ne.symm c,Fin.val_inj]

include ws in
theorem fare_one (u : R.ofAxis i = k) :
    fare z k W i =
      if i = pin₀ then 0 else debit x g (g+1) pin₀ (wageOn N x (g+1) i) (W i) := by
  rw [fare,debit,adjustAt,early_one r u,cap_one r,raw_one r (sample r ws u).here]

omit r in
theorem descend (a : Travel x s E₀ g t j i) :
    φ (E₀ t (axis F i)) = φ (E₀ g (axis F i)) + shear x g t i * φ (E₀ g (axis F j)) := by
  rw [a.base,a.hub,map_sub,map_smul,smul_eq_mul,sub_add_cancel]

omit r in
theorem descend_row (a : Travel x s E₀ g t j j)
    (h : ∀ i, Z i ≠ 0 → Travel x s E₀ g t j i)
    (atTop : ∀ v, φ (E₀ g v) = v j) :
    φ (E₀ t Z) = probe x g t j Z := by
  have e := atTop Z
  have J := atTop (axis F j)
  rw [a.hub] at J
  rw [Pale.load h,map_sub,map_smul,J,smul_eq_mul,show axis F j j = 1 by simp [axis],mul_one] at e
  linear_combination e

end Flood
end NR15.Flag.Ordered
