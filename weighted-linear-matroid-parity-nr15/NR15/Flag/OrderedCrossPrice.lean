import NR15.Flag.OrderedAbove

/-! The exact contact and the physical contact agree at a tight
pair even if the stored column has discarded one or more high-price
corrections in its history. -/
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
local notation "Area" => zone F (grove R k)

variable {x₀ y₀ : Fin N → F} {t w : ℤ}

variable {u v : z.Tops}
  (clean : NoInside R D.B)
  (a : Remote B E z.hubs)
  (m : z.boss u = k) (n : z.boss v = k)
  (d : u ≠ v)

include clean a m n d in
theorem cross (c : x ∈ zone F (grove z.hubs u)) (e : y ∈ zone F (grove z.hubs v)) :
    B.val (E x) (E y) = (matrixForm z.K_alt).val x y := by
  rw [← Hubs.columns x,← Hubs.columns y]
  simp only [map_sum,LinearMap.sum_apply]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  by_cases h : x i = 0
  · simp [h]
  by_cases l : y j = 0
  · simp [l]
  have q := at_axis clean a m n d (i:=i) (j:=j) (zone_iff.mp c i h) (zone_iff.mp e j l)
  simp [q,matrix_at]

include clean a m n d in
theorem adjusted_contact (c : x ∈ zone F (grove z.hubs u)) (e : y ∈ zone F (grove z.hubs v))
    (g : Below P₀ b x x₀) (f : Below P₀ r y y₀) :
    (Tier.Tree.contact z).val x₀ y₀ =
      if b+r = 0 then B.val (E x) (E y) else 0 := by
  rw [contact clean a m n d (g.zone c) (f.zone e) g.value f.value]
  split
  next t =>
    rw [cross clean a m n d (g.zone c) (f.zone e),cross clean a m n d c e]
    exact matched z.K_legal g f t
  rfl

end Shadow
end NR15.Flag.Ordered
