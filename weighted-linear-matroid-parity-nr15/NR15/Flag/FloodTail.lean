import NR15.Flag.RibbonUnder
import NR15.Flag.SpectrumAxis

/-! During a run of same-pivot layers, terms strictly cheaper
than the original pivot never acquire another correction. -/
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


namespace Pale
open TF
variable {V : Type} [AddCommGroup V] [Module F V]
    {B : Wedge.Form F V} {E : ℕ → (Fin N → F) →ₗ[F] V}
    {d₀ : Ledger F N L} {W : Fin d₀.n → V} {p₀ : ℤ}
    {a : Fold.Slot x} {b₀ : Level.Sound N x}
    (o : Level.Own x N) (sum : ∀ i : Fin N, Pile.Sums i.val (x.2 i.val))

open Fold.Wave
variable {t : ℕ}



variable {X X₀ : Fin N → F} {r b : ℤ}


variable (a₀ : Travel x s E g t j j) (v : ∀ i, X i ≠ 0 → Travel x s E g t j i)



variable (low : Shadow.Below (wageOn N x t) b X X₀)
    (free : X₀ j = 0)
    (color : solid s r X)

variable {Y₁ : Fin N → F}
    (mate : ∀ i, Y₁ i ≠ 0 → Travel x s E g t j i)
    (shown : Shadow.Below (wageOn N x t) (wageOn N x t j) Y₁ (axis F j))
    (tint : solid s (s j) Y₁)


def drift (x : Cabinet F) (g t : ℕ) (j : Fin N) (Y₁ : Fin N → F)
    (b : ℤ) (X : Fin N → F) :=
  carry x g t j b X + debit x g t j b X • (axis F j - Y₁)

include shown
theorem copy_at : Y₁ j = 1 := by
  simpa [axis] using (shown.exact j).symm

theorem copy_low (h : Y₁ i ≠ 0) (u : i ≠ j) :
    wageOn N x t i < wageOn N x t j := by
  apply lt_of_le_of_ne (shown.bound _ h)
  intro r
  have e := shown.exact i
  exact h (by simpa [r,axis,u] using e.symm)

include mate
theorem copy_across (h : Y₁ i ≠ 0) (u : i ≠ j) :
    wageOn N x g i < b + wageOn N x t j - wageOn N x g j ∨ b < wageOn N x t j := by
  have := copy_low shown h u
  have := (mate i h).rate u
  omega

theorem copy_shown (m : Travel x s E g t j j) :
    Shadow.Below (wageOn N x g) (wageOn N x g j) Y₁ (axis F j) := by
  have h (i : Fin N) (n : Y₁ i ≠ 0) (u : i ≠ j) : wageOn N x g i < wageOn N x g j := by
    have := m.rise
    have := (mate i n).rate u
    have := copy_low shown n u
    omega
  refine ⟨fun i e => ?_,fun i => ?_⟩
  · by_cases u : i = j
    · rw [u]
    exact (h i e u).le
  by_cases u : i = j
  · subst i
    simp [copy_at shown,axis]
  by_cases w : Y₁ i = 0
  · simp [w,axis,u]
  simp [axis,u,ne_of_lt (h i w u)]

theorem copy_still : E g Y₁ = E t Y₁ := by
  rw [← Hubs.columns Y₁,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : Y₁ i = 0
  · simp [h]
  have y := mate i h
  have p : shear x g t i = 0 := by
    by_contra u
    exact (copy_low shown h (fun t => u (y.clean t))).not_ge (y.fair u).2
  rw [map_smul,map_smul,y.base,p,zero_smul,sub_zero]

include v a₀ in
theorem drift_pull : E g (drift x g t j Y₁ b X) = E t X - debit x g t j b X • E t Y₁ := by
  rw [drift,map_add,carry_pull a₀ v,map_smul,map_sub,a₀.hub,copy_still mate shown,smul_sub]
  abel

include v low color
theorem drift_difference (m : drift x g t j Y₁ b X i ≠ carry x g t j b X i) :
    wageOn N x g i < b + wageOn N x t j - wageOn N x g j ∧ s j = r ∧ Y₁ i ≠ 0 := by
  have h : debit x g t j b X ≠ 0 := fun e => m (by simp [drift,e])
  have hz : probe x g t j X ≠ 0 := fun e => h (by simp [debit,e])
  obtain ⟨p,q⟩ := paid v low color hz
  have u : i ≠ j := by
    intro w
    subst i
    exact m (by simp [drift,copy_at shown,axis])
  have e : Y₁ i ≠ 0 := fun y => m (by simp [drift,y,axis,u])
  exact ⟨(copy_across mate shown (b:=b) e u).resolve_right p.not_gt,q,e⟩

include tint in
theorem drift_color : solid s r (drift x g t j Y₁ b X) := by
  intro i n
  by_cases e : drift x g t j Y₁ b X i = carry x g t j b X i
  · exact carry_color v low color _ (e ▸ n)
  obtain ⟨_,w,m⟩ := drift_difference v low color mate shown e
  exact (tint i m).trans w

include free in
theorem drift_price :
    Shadow.Below (wageOn N x g) (b + wageOn N x t j - wageOn N x g j)
      (drift x g t j Y₁ b X) X₀ := by
  have k := covered v low free
  constructor
  · intro i n
    by_cases e : drift x g t j Y₁ b X i = carry x g t j b X i
    · exact k.bound _ (e ▸ n)
    exact (drift_difference v low color mate shown e).1.le
  intro i
  rw [k.exact]
  split
  next t => exact by_contradiction fun h =>
    t.not_lt (drift_difference v low color mate shown (Ne.symm h)).1
  rfl

end Pale
end NR15.Flag.Ordered

