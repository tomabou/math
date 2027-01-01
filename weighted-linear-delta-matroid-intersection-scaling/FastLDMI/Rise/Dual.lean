import FastLDMI.Stability.Main
import FastLDMI.Ports.Probe

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Rise
open Polar
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {h i j k : V}
  {P R : Rep V K} {A : Matrix V V K} {x y : H V → K} {f r : V → K} {q : V → ℤ}
  {J : Finset V} {T S : Table V K} {b : ℤ}

def cut (f : V → K) (h : V) : V → K := fun j => if j = h then 0 else f j

@[simp] theorem cut_here (f : V → K) (h : V) : cut f h h = 0 := if_pos rfl

theorem cut_dot (d : pos x h = 0) (f : V → K) :
    cut f h ⬝ᵥ X h x = f ⬝ᵥ pos x := by
  refine sum_congr rfl fun j _ => ?_
  by_cases t : j = h
  · subst j; rw [cut_here,d,zero_mul,mul_zero]
  rw [X_away h x j t,cut,if_neg t]

theorem scaled (f : V → K) (h : V) (a : K) :
    a • f = (a * f h) • Star.unitVec K h + a • cut f h := by
  ext j
  by_cases t : j = h
  · subst j; simp [Star.delta]
  simp [Star.delta,cut,t,Ne.symm t]

theorem dual_reader (u : IsUnit A.det) (e : y = Polar.basis A *ᵥ x)
    (z : Y i y = 0) : A i ⬝ᵥ pos x = 0 ∧ ∃ a : K, mom x = a • A i := by
  obtain ⟨d,a,p⟩ := (Y_zero_iff i y).mp z
  rw [e,basis_mv] at d p
  change A i ⬝ᵥ pos x = 0 at d
  change (A⁻¹)ᵀ *ᵥ mom x = _ at p
  have m := congrArg (Aᵀ *ᵥ ·) p
  dsimp only at m
  rw [mulVec_mulVec,← transpose_mul,nonsing_inv_mul _ u,transpose_one,one_mulVec,
    mulVec_smul,Star.unitVec,mulVec_single_one] at m
  exact ⟨d,a,m⟩

theorem exchange_test (u : IsUnit A.det) (p : Plane P) (d : Polar.Even P)
    (n : cut (A i) h ≠ 0) (t : Tests P h (cut (A i) h)) :
    Tests (Polar.basis A * P) i (cut (A⁻¹ h) i) := by
  obtain ⟨R,o⟩ := opposite_exists _ _ n
  have b := (o.test p d).mp t
  rintro y ⟨a,rfl⟩ z g
  rw [← mulVec_mulVec] at z g ⊢
  let x := P *ᵥ a
  let y := Polar.basis A *ᵥ x
  have e : Polar.basis A⁻¹ *ᵥ y = x := by
    rw [show y = _ from rfl,mulVec_mulVec,basis_mul,nonsing_inv_mul _ u,basis_one,one_mulVec]
  have v : pos x h = 0 := by
    have r : A⁻¹ h ⬝ᵥ pos y = 0 := (cut_dot ((Y_zero_iff i y).mp z).1 _).symm.trans g
    rw [← e,basis_mv]; exact r
  obtain ⟨k,c,w⟩ := dual_reader u (x:=x) (y:=y) rfl z
  have f : On R x := by
    rw [o.criterion,Y_eq (cut_here ..),cut_dot v]
    exact ⟨⟨v,_,_,w.trans (scaled _ _ c)⟩,k⟩
  change Polar.basis A *ᵥ x = 0
  rw [b x ⟨a,rfl⟩ f,mulVec_zero]


end
end FastLDMI.Rise
