import FastLDMI.Arbor.Extend

/-!
# A fan on an ordinary pair has determinant one

There is no field division in the update of the leaf record.
-/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arbor
open Polar
noncomputable section
variable {V K U : Type} [Field K] [DecidableEq V] [Fintype U] [DecidableEq U]
  {P : Input V K} {C : V → Prop} {h i j : V}
  {L R J M N : Matrix V V K} {q r : V → ℤ} {e : U → V} {k a : U}
  {g : V → K} {l : ℤ}

theorem inBasis_mul (L R J : Matrix U U K) :
    Table.inBasis (L * R) J = Table.inBasis L (Table.inBasis R J) := by
  simp only [Table.inBasis,Matrix.mul_inv_rev,transpose_mul,Matrix.mul_assoc]

theorem inBasis_same {B D : Matrix U U K} (u : IsUnit D.det)
    (w : Dᵀ * B * D = B) : Table.inBasis D B = B := by
  have t : (D⁻¹)ᵀ * Dᵀ = 1 := by rw [← transpose_mul,mul_nonsing_inv _ u,transpose_one]
  calc
    _ = Table.inBasis D (Dᵀ * B * D) := by rw [w]
    _ = _ := by
      rw [Table.inBasis,← Matrix.mul_assoc,← Matrix.mul_assoc,t,Matrix.one_mul,
        Matrix.mul_assoc,mul_nonsing_inv _ u,Matrix.mul_one]

theorem two {B : Matrix U U K} (d : k ≠ a) (u : ({k,a} : Finset U) = univ)
    (z : Alt B) {f : U → K} (v : f k = 1) : Table.inBasis (fan k f) B = B := by
  have y (i : U) : i = k ∨ i = a := by
    have t : i ∈ ({k,a} : Finset U) := by rw [u]; simp
    simpa using t
  apply inBasis_same (fan_unit v)
  ext i j
  rw [Matrix.mul_apply,← u,sum_pair d,Matrix.mul_apply,Matrix.mul_apply,← u,
    sum_pair d,sum_pair d]
  rcases y i with hi|hi <;> rcases y j with hj|hj <;>
    simp [hi,hj,fan,Ne.symm d,v,z.diag,z.skew a k] <;> ring

namespace Pair
variable (y : Pair P C h q L R J) (p : Alt P.mat)
include y

theorem alt [Fintype V] (p : Alt P.mat) (b : C i) (d : C j) :
    (i = j → J i j = 0) ∧ J i j = -J j i := by
  classical
  have z : Alt (J.submatrix (Subtype.val : Subtype C → V) Subtype.val) := by
    rw [y.contact (Span.subtype C)]
    apply Table.inBasis_alt
    apply alt_neg
    exact ⟨fun _ => p.diag _,fun _ _ => p.skew _ _⟩
  exact ⟨fun t => by subst j; exact z.diag ⟨i,b⟩,z.skew ⟨i,b⟩ ⟨j,d⟩⟩

theorem retouch [Fintype V] (p : Alt P.mat)
    (v : Retouch C h g M L) (u : g h = 1) (step : Shift C h q r l)
    (record : ∀ i j, C i → C j → M i j = N i j) : Pair P C h r M N J := by
  have one := step h y.hub
  have other := step _ y.partner
  rw [if_pos rfl] at one
  rw [if_neg (Ne.symm y.ne)] at other
  refine ⟨y.two,y.ne,y.returnTo,?_,?_,record,?_,?_,?_⟩
  · have := y.parity; omega
  · have := y.amount; omega
  · intro W _ _ e s
    obtain ⟨k,b⟩ := s.fill _ y.hub
    rw [v s k b,det_mul]
    exact (fan_unit (by simp [b,u])).mul (y.unit s)
  · intro W _ _ e s
    obtain ⟨k,b⟩ := s.fill _ y.hub
    obtain ⟨a,d⟩ := s.fill _ y.partner
    have z : Alt (J.submatrix e e) := by
      rw [y.contact s]
      apply Table.inBasis_alt; apply alt_neg
      exact ⟨fun _ => p.diag _,fun _ _ => p.skew _ _⟩
    rw [v s k b,inBasis_mul,← y.contact s,Arbor.two (y.separate b d) (y.all s b d) z
      (show (g ∘ e) k = 1 from by simp [b,u])]
  intro i j b d n
  have diff : i ≠ j := fun t => n ((y.alt p b d).1 t)
  have g₀ := y.price _ _ b d n
  have gi := (y.two _).mp b
  have gj := (y.two _).mp d
  grind

end Pair
end
end FastLDMI.Arbor
