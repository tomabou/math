module

public import Delta.Candidates

/-! Companion matrices. A monic candidate is irreducible precisely when
none of the smaller positive Frobenius periods occurs among its roots.
Testing invertibility realizes these tests over the input field. -/
@[expose] public section

namespace Delta
open Matrix Polynomial Finset Function
noncomputable section

variable {k F K : Type*} [Field k] [Field F] [Field K] {l : ℕ}
    {a : Fin l → k} {x : K}

theorem Chart.Enc.unit {v : Chart F K l} {A : Sq F l} {x : Fin l → K}
    (h : v.Enc A x) (hx : ∀ i, x i ≠ 0) : IsUnit A := by
  have hu : (v.read A).det ≠ 0 := by
    rw [h,det_diagonal]
    exact prod_ne_zero_iff.mpr fun i _ => hx i
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  intro he
  apply hu
  change (v.V*v.f.mapMatrix A*v.V⁻¹).det = 0
  rw [det_mul,det_mul,← RingHom.map_det,he,map_zero,mul_zero,zero_mul]

namespace Seed
variable (ι : k →+* F) (f : F →+* K)

def companion (a : Fin l → k) : Sq F l :=
  of fun i j => if h : j.val+1 < l then
    (1 : Sq F l) i ⟨j.val+1,h⟩ else ι (a i)

def row (l : ℕ) (x : K) (j : Fin l) := x ^ j.val

theorem eval_vec (g : k →+* K) (x : K) (a : Fin l → k) :
    eval₂ g x (vector a) = ∑ i, g (a i) * x ^ i.val := by
  simp only [vector,eval₂_finsetSum,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]

theorem eigen (hx : eval₂ (f.comp ι) x (poly a) = 0) :
    row l x ᵥ* f.mapMatrix (companion ι a) = x • row l x := by
  ext j
  simp only [row,vecMul,dotProduct,RingHom.mapMatrix_apply,Matrix.map_apply,
    companion,of_apply,Pi.smul_apply,smul_eq_mul]
  by_cases hj : j.val+1 < l
  · simp [hj,Matrix.one_apply,apply_ite f,mul_ite,pow_succ,mul_comm]
  · have hj' : j.val+1 = l := by omega
    rw [poly,eval₂_sub,eval₂_pow,eval₂_X,eval_vec,sub_eq_zero] at hx
    simp only [hj,↓reduceDIte]
    simp only [← pow_succ',hj',hx,RingHom.comp_apply]
    exact sum_congr rfl fun _ _ => mul_comm _ _

theorem spectral [Finite k] [IsAlgClosed K] (hl : 0 < l) (hg : Irreducible (poly a)) :
    ∃ (v : Chart F K l) (θ : Fin l → K), v.f = f ∧ v.Enc (companion ι a) θ ∧
      ∀ i, eval₂ (f.comp ι) (θ i) (poly a) = 0 := by
  have h := roots hg (f.comp ι)
  rw [poly_deg a hl] at h
  obtain ⟨θ,e,t⟩ := h
  let v : Chart F K l := ⟨f,vandermonde θ,isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr e)⟩
  refine ⟨v,θ,rfl,v.enc_of _ _ ?_,t⟩
  ext i j
  rw [diagonal_mul]
  exact congrFun (eigen ι f (t i)) j

theorem eigen_power {A : Sq K l} {u : Fin l → K} (h : u ᵥ* A = x • u) (n : ℕ) :
    u ᵥ* A^n = x^n • u := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,← vecMul_vecMul,ih,smul_vecMul,h,smul_smul,← pow_succ]

theorem period_nonunit (hl : 0 < l) (hx : eval₂ (f.comp ι) x (poly a) = 0)
    {n : ℕ} (hn : x^n = x) : ¬IsUnit ((companion ι a)^n - companion ι a) := by
  intro h
  have hu := h.map (f.mapMatrix)
  rw [map_sub,map_pow] at hu
  have he := eigen ι f hx
  have hz : row l x = 0 := by
    apply (vecMul_injective_iff_isUnit.mpr hu)
    dsimp only
    rw [vecMul_sub,eigen_power he,he,hn,sub_self,zero_vecMul]
  have := congrFun hz ⟨0,hl⟩
  simp [row] at this

def Pass (l : ℕ) (p : ℕ) (A : Sq F l) :=
  ∀ j : Fin l, 0 < j.val → IsUnit (A^(p^j.val)-A)

include f in
theorem test_iff [Finite k] [IsAlgClosed K] (hl : 0 < l) (a : Fin l → k) :
    Pass l (Nat.card k) (companion ι a) ↔ Irreducible (poly a) := by
  constructor
  · intro h
    have hd := poly_deg a hl
    have hp : 0 < (poly a).natDegree := hd.symm ▸ hl
    obtain ⟨g,hg,d⟩ := exists_irreducible_of_natDegree_pos hp
    apply (associated_of_dvd_of_natDegree_le d (ne_zero_of_natDegree_gt hp) ?_).irreducible hg
    rw [hd]
    by_contra! hlt
    obtain ⟨θ,_,root⟩ := roots hg (f.comp ι)
    let x := θ ⟨0,hg.natDegree_pos⟩
    have hr : eval₂ (f.comp ι) x g = 0 := root _
    have hx := (root_dvd hg hr).mpr d
    have ht := (root_dvd hg hr).mpr (hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp dvd_rfl)
    rw [eval₂_sub,eval₂_pow,eval₂_X,sub_eq_zero] at ht
    exact period_nonunit ι f hl hx ht (h ⟨g.natDegree,hlt⟩ hg.natDegree_pos)
  · intro hg j hj
    obtain ⟨v,θ,_,e,r⟩ := spectral ι f hl hg
    apply ((e.pow _).sub e).unit
    intro i he
    have h : (poly a) ∣ X^(Nat.card k ^ j.val) - X :=
      (root_dvd hg (r i)).mp (by rw [eval₂_sub,eval₂_pow,eval₂_X]; exact he)
    have ht := hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr h
    rw [poly_deg a hl] at ht
    exact (not_le.mpr j.isLt) (Nat.le_of_dvd hj ht)

end Seed
end
end Delta
