import NR15.Flag.OrderedRemote

/-! Local tight contacts are the actual physical contacts between
different children, masked by the two prices. A stored full table
can therefore be reused throughout a bottom-up pass. -/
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

variable {u v : z.Tops}
  (clean : NoInside R D.B)
  (a : Remote B E z.hubs)
  (m : z.boss u = k) (n : z.boss v = k)
  (d : u ≠ v)

include clean a m n d in
theorem at_axis {j : Fin N} (c : z.hubs.ofAxis i = u) (e : z.hubs.ofAxis j = v) :
    B.val (E (axis F i)) (E (axis F j)) = z.K i j := by
  rw [a i j (by rw [c,e]; exact d)]
  have t : R.ofAxis i = k := (z.belongs _).symm.trans ((congrArg z.boss c).trans m)
  have h : R.ofAxis j = k := (z.belongs _).symm.trans ((congrArg z.boss e).trans n)
  change z.mat i j = _
  rw [z.mat_at]
  simp only [Wedge.home,clean i j (t.trans h.symm),
    clean i (R.hub _) (t.trans (h.symm.trans (R.own _).symm)),
    clean (R.hub _) j ((R.own _).trans (t.trans h.symm)),
    clean (R.hub _) (R.hub _) ((R.own _).trans (t.trans (h.symm.trans (R.own _).symm))),
    mul_zero,add_zero]

include clean a m n d in
theorem contact (c : x ∈ zone F (grove z.hubs u)) (e : y ∈ zone F (grove z.hubs v))
    (f : solid P₀ b x) (g : solid P₀ r y) :
    (Tier.Tree.contact z).val x y =
      if b+r = 0 then B.val (E x) (E y) else 0 := by
  by_cases t : b + r = 0
  · rw [ite_eq_left t,← Hubs.columns x,← Hubs.columns y]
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
    simp [map_smul,q,contact_axis,f i h,g j l,t]
  rw [ite_eq_right t]
  by_contra y₀
  obtain ⟨j,h,q⟩ := supports y₀
  rw [← LinearMap.flip_apply] at q
  obtain ⟨i,r,l⟩ := supports q
  rw [LinearMap.flip_apply,contact_axis,f _ r,g _ h,ite_eq_right t] at l
  exact l rfl

end Shadow
end NR15.Flag.Ordered
