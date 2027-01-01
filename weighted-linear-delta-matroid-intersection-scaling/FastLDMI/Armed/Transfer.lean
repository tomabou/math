import FastLDMI.Small.Internal

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Armed
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}

theorem read (t : Plane S) (n : j ≠ i) (w : Shows S (pattern j i))
    (v : IsUnit A.det) : ∃ y, A j y ≠ 0 ∧ Tests S i (cut (A⁻¹ y) i) := by
  let z := stem j (slope S (pattern j i))
  let x := put (flat i) z 0
  have g : X i x = z := top_put ..
  have u : Y i x = 0 := bot_put ..
  have a : pos x i = 0 := ((Y_zero_iff i x).mp u).1
  have h : pos x j = 1 := by
    rw [← X_away i x j n,g]
    simp [z,stem_cell,(w.alt t).diag]
  have b : A j ⬝ᵥ (A⁻¹ *ᵥ pos x) ≠ 0 := by
    change (A *ᵥ A⁻¹ *ᵥ pos x) j ≠ 0
    rw [mulVec_mulVec,mul_nonsing_inv _ v,one_mulVec,h]; exact one_ne_zero
  obtain ⟨y,_,e⟩ := exists_ne_zero_of_sum_ne_zero b
  obtain ⟨p,k⟩ := mul_ne_zero_iff.mp e
  refine ⟨y,p,(w.test_iff t (single_pattern j i)).mpr ?_⟩
  change cut (A⁻¹ y) i ⬝ᵥ z ≠ 0
  rw [← g,cut_dot a]
  exact k

/-- A two-coordinate exposure after a change of basis needs
two different coordinates already exposed before it. -/
theorem transfer (t : Plane R) (u : Polar.Even R) (v : IsUnit A.det)
    (n : j ≠ i) (w : Shows (Polar.basis A * R) (pattern j i)) :
    ∃ x y, y ≠ x ∧ A i x ≠ 0 ∧ A j y ≠ 0 ∧ Shows R (pattern y x) := by
  have p := (basis_iso v).map t
  have d := (basis_count v).even t u
  obtain ⟨y,b,a⟩ := read p n w v
  have e : cut (A⁻¹ y) i ≠ 0 := by
    intro g
    rw [g] at a
    obtain ⟨r,h,k,m⟩ := over p d i
    exact m (a _ h k (zero_dotProduct _))
  have k := exchange_test (isUnit_nonsing_inv_det _ v) p d e a
  rw [← Matrix.mul_assoc,basis_mul,nonsing_inv_mul _ v,basis_one,Matrix.one_mul,
    nonsing_inv_nonsing_inv _ v] at k
  obtain ⟨x,c,r⟩ := show_position t u k
  have g : x ≠ y := fun f => c (by rw [f,cut_here])
  rw [cut,if_neg g] at c
  rw [pattern_pair g,Finset.pair_comm,← pattern_pair g.symm] at r
  exact ⟨x,y,g.symm,c,b,r⟩


end
end FastLDMI.Armed
