import FastLDMI.Window.Conform.Rise
import FastLDMI.Window.Conform.Lens

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional
noncomputable section
namespace Conform
variable {V U K : Type} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U] [Field K]
  {i j h k : V} {l t : ℤ} {p q r : V → ℤ} {f g : V → K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {C D : V → Prop} {m d : V → V} {e : U → V} {x y : Store V K}

def clan (m : V → V) (i : V) := fun j => m j = m i

omit [DecidableEq V] [Fintype V] in
theorem closed_clan (p : Closed m C) (u : C i) :
    Arbor.region C m (m i) = clan m i := by
  ext j; exact and_iff_right_of_imp fun s => (p s).mpr u

omit [DecidableEq V] [Fintype V] in
theorem closed_all (m : V → V) : Closed m Arbor.All := fun _ _ _ => Iff.rfl

/-- Reorientation below a partial cut, with neither dual feasibility
nor a choice of global basis required at that cut. -/
structure Mirror (P : Tier.Book V K) (Y : Tier.Bin V K)
    (x y : Store V K) (A : Matrix V V K) : Prop where
  labels : ∀ i j, x.m i = x.m j ↔ y.m i = y.m j
  fixed : ∀ i, y.m (y.m i) = y.m i
  parity : ∀ i, x.q i % 2 = y.q i % 2
  compatible : Polar.Compatible y.q x.q A
  aligned : Aligned x.m A
  contact : y.B = A⁻¹ᵀ * x.B * A⁻¹
  lift : ∀ i M, Stored P Y (clan x.m i) (x.m i) x.q M (x.nodes (x.m i)) →
    Stored P Y (clan x.m i) (y.m i) y.q (Polar.basis A*M) (y.nodes (y.m i))
  guard : ∀ i t, Tier.Guard Y (clan x.m i) (x.m i) (x.nodes (x.m i)) t →
    Tier.Guard Y (clan x.m i) (y.m i) (y.nodes (y.m i)) t

namespace Mirror
variable (a : Mirror P Y x y A)

theorem refl (P : Book V K) (Y : Tier.Bin V K) (p : ∀ i, x.m (x.m i) = x.m i) :
    Mirror P Y x x 1 := by
  refine ⟨fun _ _ => Iff.rfl,p,fun _ => rfl,⟨by simp,?_,rfl⟩,.one x.m,
    by simp,fun _ _ s => by simpa using s,fun _ _ s => s⟩
  intro i j s
  by_cases h : i = j
  · exact h ▸ le_rfl
  simp [one_apply,h] at s

include a
theorem clans (i : V) : clan y.m i = clan x.m i := by
  ext; exact (a.labels _ _).symm

theorem closed (p : Closed x.m C) : Closed y.m C := fun _ _ h => p ((a.labels _ _).mpr h)

theorem clear (p : Closed x.m C) (u : Tier.Clear Y C x t) : Tier.Clear Y C y t := by
  intro i z
  rw [closed_clan (a.closed p) z,a.clans]
  exact a.guard i t (by rw [← closed_clan p z];exact u i z)

theorem total (M : Polar.Change V K) :
    slide y.B * (Polar.basis A * M) = Polar.basis A * (slide x.B * M) := by
  rw [a.contact,← Matrix.mul_assoc,← Matrix.mul_assoc,basis_slide a.compatible.unit]

theorem around {i j : V} (n : y.B i j ≠ 0) :
    ∃ h k, x.m h = x.m i ∧ x.m k = x.m j ∧ x.B h k ≠ 0 ∧
      x.q h ≤ y.q i ∧ x.q k ≤ y.q j := by
  rw [a.contact,mul_apply] at n
  obtain ⟨k,_,d⟩ := exists_ne_zero_of_sum_ne_zero n
  have w := right_ne_zero_of_mul d
  have b := left_ne_zero_of_mul d
  rw [mul_apply] at b
  obtain ⟨h,_,z⟩ := exists_ne_zero_of_sum_ne_zero b
  have f : A⁻¹ h i ≠ 0 := left_ne_zero_of_mul z
  exact ⟨h,k,a.aligned.inverse f,a.aligned.inverse w,right_ne_zero_of_mul z,
    a.compatible.inv.filt f,a.compatible.inv.filt w⟩

theorem alt (p : Closed x.m C) (u : Cache P Y C x M) (s : Span C e) :
    Alt (y.B.submatrix e e) := by
  rw [a.contact,sub_congruence s (a.aligned.split p) a.compatible.unit]
  apply Star.alt_of_quad
  intro v
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,
    transpose_transpose,Star.alternating (u.alt s)]

end Mirror

end Conform

end
end FastLDMI.Gliding
