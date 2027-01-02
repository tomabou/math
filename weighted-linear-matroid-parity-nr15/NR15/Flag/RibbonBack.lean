import NR15.Flag.OrderedCrossPrice
import NR15.Flag.OrderedAbove

/-! Pull a shadow from the end of a same-pivot run through one
of its layers. The real arm vanishes at the retained stem. -/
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

namespace Shadow
open TF
variable {V : Type} [AddCommGroup V] [Module F V] {B : Wedge.Form F V}
  {E : (Fin N → F) →ₗ[F] V}
  {x y : Fin N → F} {l : H} {b r : ℤ}
local notation "P₀" => Drain.before R p h
local notation "Area" => Ordered.zone F (grove R k)

variable {x₀ y₀ : Fin N → F} {t w : ℤ}



local notation "head₀" => (R.hub k)
local notation "α₀" => (Drain.before R p h head₀)
local notation "headAxis" => (axis F head₀)
local notation "age" => ((Prod.fst (h head₀) : ℕ) : ℤ)

variable (a : Loaded R s p h P)
    (inside : x ∈ Ordered.zone F (grove R k))
    (shown : Below p (b-((h (R.hub k)).1:ℤ)) x x₀)
    (free : x₀ (R.hub k) = 0)

namespace Below


include a inside shown free in
theorem earlier : Below P₀ b x x₀ := by
  constructor
  · intro i u
    have t := shown.bound i u
    by_cases m : i = head₀
    · subst i
      rw [upper_price]
      omega
    rw [lower_price a i (zone_iff.mp inside i u) m]
    omega
  intro i
  by_cases t : i = head₀
  · subst i
    rw [free]
    split
    next v =>
      rw [upper_price] at v
      by_contra u
      have c := shown.bound _ (Ne.symm u)
      have y := shown.exact head₀
      rw [ite_eq_left (by omega),free] at y
      exact u y
    rfl
  rw [shown.exact]
  by_cases y : x i = 0
  · simp [y]
  rw [lower_price a i (zone_iff.mp inside i y) t]
  split_ifs <;> first | rfl | omega

include inside in
theorem inverse (z : Layer R p s h P) :
    back z x = x - (raw z k x - x head₀) • headAxis := by
  have g : back z x ∈ Area := back_zone z inside
  have off (i : Fin N) (w : i ≠ head₀) : back z x i = x i := by
    have t := outside z.coeff g w
    change z.L (back z x) i = back z x i at t
    rw [(reverse z).1] at t
    exact t.symm
  have e : back z x - x = (back z x head₀ - x head₀) • headAxis := by
    ext i
    by_cases t : i = head₀
    · simp [axis,t]
    simp [axis,t,off i t]
  have q : raw z k headAxis = 1 := by
    have v := congrArg z.L (back_axis z k)
    rw [(reverse z).1] at v
    rw [raw,LinearMap.comp_apply,← v]
    simp [coord,axis]
  have u := congrArg (raw z k) e
  have w : raw z k (back z x) = x head₀ := by
    rw [raw,LinearMap.comp_apply,(reverse z).1]
    rfl
  rw [map_sub,map_smul,w,q,smul_eq_mul,mul_one] at u
  rw [← u,← neg_sub (raw z k x) (x (R.hub k)),neg_smul] at e
  exact (sub_eq_iff_eq_add.mp e).trans (by simp only [sub_eq_add_neg]; rw [add_comm])

end Below
end Shadow
end NR15.Flag.Ordered

