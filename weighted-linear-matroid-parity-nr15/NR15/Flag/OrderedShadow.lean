import NR15.Flag.OrderedInactive

/-! Real axes may stay in the uncompressed coordinate system.
The pullback on one part consists of subtracting a multiple of its
physical pivot, including for triangularly corrected arms. -/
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
variable {u n : ℕ} {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}

namespace Shadow
open TF
variable {V : Type} [AddCommGroup V] [Module F V] {B : Wedge.Form F V}
  {E : (Fin N → F) →ₗ[F] V}
  {x y : Fin N → F} {l : H} {b r : ℤ}
local notation "P₀" => Drain.before R p h
local notation "Area" => zone F (grove R k)

def back (z : Layer R p s h P) := offsetMap (Wedge.home R) (-z.coeff)
def raw (z : Layer R p s h P) (k : H) := (coord F (R.hub k)).comp z.L

theorem reverse (z : Layer R p s h P) :
    Function.LeftInverse z.L (back z) ∧ Function.LeftInverse (back z) z.L := by
  have e (i : Fin N) : z.coeff (Wedge.home R i) = 0 := z.shear.pinned i
  have a (i : Fin N) : z.L (back z (axis F i)) = axis F i ∧
      back z (z.L (axis F i)) = axis F i := by
    simp [back,Peel.L,offset_axis,map_add,map_smul,e]
  constructor
  · intro x; rw [← Hubs.columns x]; simp only [map_sum,map_smul,fun i => (a i).1]
  intro x; rw [← Hubs.columns x]; simp only [map_sum,map_smul,fun i => (a i).2]

theorem back_axis (z : Layer R p s h P) (k : H) :
    back z (axis F (R.hub k)) = axis F (R.hub k) := by
  have t : z.coeff (R.hub k) = 0 := by
    simpa [Wedge.home,R.own] using z.shear.pinned (R.hub k)
  simp [back,offset_axis,t]

theorem back_zone (z : Layer R p s h P) :
    Area ≤ (Area).comap (back z) := by
  apply zone_le
  intro i u
  rw [Submodule.mem_comap,back,offset_axis]
  exact add_mem (atom u) ((zone F (grove R k)).smul_mem _
    (atom ((R.own _).trans (show R.ofAxis i = k from u))))

theorem raw_zone (z : Layer R p s h P) :
    Area ≤ (Area).comap z.L := by
  apply zone_le
  intro i u
  rw [Submodule.mem_comap,Peel.L,offset_axis]
  exact add_mem (atom u) ((zone F (grove R k)).smul_mem _
    (atom ((R.own _).trans (show R.ofAxis i = k from u))))

theorem read (z : Layer R p s h P) (u : x ∈ Area)
    (a : solid P₀ b x) : trial z k x =
    if P₀ (R.hub k) = b then raw z k x else 0 := by
  have e (i : Fin N) : trial z k (x i • axis F i) =
      if P₀ (R.hub k) = b then raw z k (x i • axis F i) else 0 := by
    by_cases r : x i = 0
    · simp [r]
    have c : R.ofAxis i = k := zone_iff.mp u _ r
    have d := a i r
    rw [map_smul,map_smul]
    change x i * (trial z k (axis F i)) = _
    rw [trial_axis,raw,LinearMap.comp_apply,z.shear.entry]
    by_cases h₁ : i = R.hub k
    · subst i
      have t : z.coeff (R.hub k) = 0 := by
        simpa [Wedge.home,R.own] using z.shear.pinned (R.hub k)
      simp [t,coord,axis,d]
    simp [coord,axis,c,d,h₁,Ne.symm h₁,Wedge.home]
  rw [← Hubs.columns x,map_sum,map_sum]
  split
  next d => exact sum_congr rfl fun i _ => (e i).trans (ite_eq_left d)
  next d => exact sum_eq_zero fun i _ => (e i).trans (ite_eq_right d)

end Shadow
end NR15.Flag.Ordered
