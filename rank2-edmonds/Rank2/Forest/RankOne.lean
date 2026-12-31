import Rank2.Forest.Canonical

/-! Converting failures of the common line test to actual column witnesses. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal

variable {m : ℕ} {K J : Type} [Field K] {B : Support m} {i j : Fin m}
    {C : Mid m K} {a : Left m K} {b : Right m K} {p q : Line m}
    {R : Matrix (Line m) J K} {v : Matrix J Unit K}

section
variable [Fintype J]

theorem minor2_sum (R : Matrix (Line m) J K) (v : Matrix J Unit K)
    (q p : Line m) (c : J) :
    minor2 (R*v) (actual R c) q p =
      ∑ d, minor2 (actual R d) (actual R c) q p * v d () := by
  simp only [minor2,actual_apply,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem line_iff (hq : B q.1 = true) (hy : (R*v) q () ≠ 0) :
    OnLine B (R*v) (actual R) ↔ ¬RankTwo B (actual R) := by
  refine ⟨OnLine.noRankTwo,?_⟩
  intro he c
  refine ⟨R q c / (R*v) q (),?_⟩
  intro i hi
  have hz (j : Fin 2) : minor2 (R*v) (actual R c) q (i,j) = 0 := by
    rw [minor2_sum R v q (i,j) c]
    refine Finset.sum_eq_zero fun d _ => ?_
    have hd : minor2 (actual R d) (actual R c) q (i,j) = 0 := by
      by_contra h
      exact he ⟨d,c,q,(i,j),hq,hi,h⟩
    rw [hd,zero_mul]
  ext j ⟨⟩
  rw [Matrix.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hy,mul_comm]
  exact sub_eq_zero.mp (hz j)

theorem col_sum (R : Matrix (Line m) J K) (v : Matrix J Unit K) (i : Fin m) :
    col (R*v) i = ∑ c, v c () • col (actual R c) i := by
  ext j ⟨⟩
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,col_apply,actual_apply,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem wedge_sum {ι : Type} [Fintype ι] (b : Vec K) (v : ι → Vec K) :
    wedge b (∑ i, v i) = ∑ i, wedge b (v i) := by
  simp only [wedge,Matrix.mul_sum,Matrix.sum_apply]

theorem sum_wedge {ι : Type} [Fintype ι] (v : ι → Vec K) (b : Vec K) :
    wedge (∑ i, v i) b = ∑ i, wedge (v i) b := by
  rw [wedge_swap,wedge_sum,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => (wedge_swap _ _).symm

theorem actual_witness (M : Box2 K)
    (h : wedge (col (R*v) i) (M * col (R*v) j) ≠ 0) :
    ∃ c d, wedge (col (actual R c) i) (M * col (actual R d) j) ≠ 0 := by
  by_contra! he
  apply h
  rw [col_sum,col_sum,sum_wedge]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [smul_wedge,Matrix.mul_sum,wedge_sum]
  exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun d _ => by
    rw [Matrix.mul_smul,wedge_smul,he c d,mul_zero])

theorem orient_witness (h : orient C (R*v) i j ≠ 0) : Witness C (actual R) i j :=
  actual_witness (R := R) (v := v) (i := i) (j := j) (block C i j) h

theorem exterior_witness
    (h : wedge (col (R*v) i) (block C i j * (block C j j * col (R*v) j)) ≠ 0) :
    Exterior C (actual R) i j := by
  rw [← Matrix.mul_assoc] at h
  obtain ⟨c,d,he⟩ := actual_witness (block C i j * block C j j) h
  rw [Matrix.mul_assoc] at he
  exact Or.inr ⟨c,d,he⟩

end

theorem canonical_pass {Q : Mid m K} {t : Fin m → K}
    (ha : a * mask B K = a) (hq : B q.1 = true) (hy : b q () ≠ 0)
    (hl : OnLine B b (actual R)) (he : (canonical B a b p q).outside C Q)
    (hv : Vanishes a C b B t) : (canonical B a b p q).Pass C R Q t :=
  ⟨ha,covSpike_mask hq _,hl.factor hq hy,he,canonical_zero hv⟩

end Rank2.Forest
