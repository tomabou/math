import NR15.Flag.AuxSlice

/-! Intervening pivot additions have zero effect on matched
projected contacts, even if their coefficients have changed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Flag.Ordered
open NR15.Root NR53.Phys.Bands
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i j : Fin N}
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
  {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {a : Node N}

def restricted {V : Type} [AddCommGroup V] [Module F V] (B : Form F V)
    (d : Dual F V) (r : V) :=
  B.pull (LinearMap.id - d.smulRight r)

theorem restricted_at {V : Type} [AddCommGroup V] [Module F V] (B : Form F V)
    (d : Dual F V) (r x y : V) :
    (restricted B d r).val x y = B.val x y - d x * B.val r y - d y * B.val x r := by
  change B.val (x - d x • r) (y - d y • r) = _
  rw [map_sub B.val,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,map_sub,
    map_sub,map_smul,map_smul,B.alt,smul_zero,sub_zero,smul_eq_mul,smul_eq_mul]
  ring

namespace Boundary
variable (b : Boundary x a z k) (u : i ∈ region x a) (v : j ∈ region x a)
include b u

theorem leading (e : Slice.trial x a.2 i.val ≠ 0) :
    lowerFee x a a.1 ≤ lowerFee x a i := by
  rw [b.cost _ b.site,b.cost _ u,b.pin]
  by_cases m : i = R.hub k
  · exact le_of_eq (congrArg _ m.symm)
  rw [b.raw _ u,Shadow.raw,LinearMap.comp_apply,z.shear.entry] at e
  have h : z.coeff i ≠ 0 := by
    intro t
    apply e
    simp [t,coord,axis,Ne.symm m]
  simpa [Wedge.home,(b.space _).mp u] using (z.shear.same _ h).1

include v

theorem erase (m : lowerFee x a i + lowerFee x a j = 0) :
    trial z k (axis F i) * (contact z).val (axis F a.1) (axis F j) =
      Slice.trial x a.2 i.val * z.K a.1 j := by
  rw [← b.exact_read u,contact_axis,← b.cost _ b.site,← b.cost _ v,sample]
  split
  next t => rw [t,ite_eq_left m]
  next t =>
    rw [zero_mul]
    by_cases l : Slice.trial x a.2 i.val = 0
    · rw [l,zero_mul]
    rw [show z.K a.1 j = 0 from ?_,mul_zero]
    by_contra n
    have q := (z.K_legal a.1 j (by rw [matrix_at];exact n)).1
    rw [← b.cost _ b.site,← b.cost _ v] at q
    have w := b.leading u l
    omega

end Boundary
end NR15.Flag.Aux
