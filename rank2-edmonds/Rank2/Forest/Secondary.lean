import Rank2.Forest.Primary
import Rank2.Forest.RankOne

/-! The second column in (17) and the one-point exterior move. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal

variable {m : ℕ} {K : Type} [Field K] {C : Mid m K} {b : Right m K} {t : Fin m → K}
    {B : Support m} {r s j : Fin m} {T : Tree B}

theorem secondary_first (C : Mid m K) (b : Right m K) (t : Fin m → K) (r s j : Fin m) :
    First t (dx t s) (secondOrient (newC C t s) (newB C b t s) r j) (secondOrient C b r j)
      (wedge (block C r s * col b s) (block C r j * (block C j j * col b j)) +
        wedge (col b r) (block C r s * block C s j * (block C j j * col b j) +
          block C r j * (block C j s * block C s j * col b j +
            block C j j * (block C j s * col b s)))) :=
  (col_first C b t s r).wedge_eval ((block_first C t s r j).mul
    ((block_first C t s j j).mul (col_first C b t s j)))

theorem kill_image (hj : col b j ≠ 0) (hj' : orient C b j j ≠ 0)
    (hr : orient C b r j = 0) (hr' : secondOrient C b r j = 0) (v : Vec K) :
    wedge (col b r) (block C r j * v) = 0 := by
  obtain ⟨D,hD⟩ := transverse hj hr
  have he (w : Vec K) : wedge (col b r) (block C r j * w) = D * wedge (col b j) w := by
    rw [wedge,← Matrix.mul_assoc,hD,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul]
    rfl
  unfold secondOrient at hr'
  rw [he] at hr'
  have hz := (mul_eq_zero.mp hr').resolve_right hj'
  rw [he,hz,zero_mul]

theorem secondary_edge {x y : K}
    (hr : block C r j * (block C j j * col b j) = x • col b r)
    (hs : block C s j * (block C j j * col b j) = y • col b s)
    (hj : col b j ≠ 0) (hj' : orient C b j j ≠ 0)
    (h₁ : orient C b r j = 0) (h₂ : secondOrient C b r j = 0)
    (hu : orient C b r s ≠ 0)
    (hz : secondOrient (newC C t s) (newB C b t s) r j = 0) :
    x = y := by
  have he := (secondary_first C b t r s j).test (dx_ne t s) hz
  rw [hr,Matrix.mul_assoc (block C r s),hs,Matrix.mul_smul,wedge_smul,
    wedge_swap (block C r s * col b s),wedge_add,wedge_smul,kill_image hj hj' h₁ h₂,
    add_zero,mul_neg,neg_add_eq_sub,sub_eq_zero] at he
  exact (mul_right_cancel₀ hu he).symm

theorem secondary_along (ho : T.Oriented C b) (hl : Live B b) (hj : col b j ≠ 0)
    (h : ¬Found T b C j t) : Along B b C j (block C j j * col b j) := by
  by_cases he : orient C b j j = 0
  · obtain ⟨z,hz⟩ := (parallel hj).mp he
    obtain ⟨x,hx⟩ := primary_along ho hl hj h
    refine ⟨z*x,fun i hi => ?_⟩
    rw [hz,Matrix.mul_smul,hx i hi,smul_smul]
  have hz (i : Fin m) (hi : B i = true) : orient C b i j = 0 ∧ secondOrient C b i j = 0 := by
    by_contra! hne
    exact h (Or.inl ⟨i,hi,or_iff_not_imp_left.mpr fun hh => hne (not_not.mp hh)⟩)
  obtain ⟨x,hx⟩ := (parallel (hl _ T.mem)).mp (hz _ T.mem).2
  refine ⟨x,T.descend (P := fun i =>
    block C i j * (block C j j * col b j) = x • col b i) hx ?_⟩
  intro i hi hn ih
  have hp := T.stays _ hi
  obtain ⟨y,hy⟩ := (parallel (hl i hi)).mp (hz i hi).2
  have htrial : secondOrient (newC C t i) (newB C b t i) (T.parent i) j = 0 := by
    by_contra hz'
    exact h (Found.of_badAt hi hp (Or.inr (Or.inl rfl)) (Or.inr hz'))
  have ex := secondary_edge ih hy hj he (hz _ hp).1 (hz _ hp).2 (ho i hi hn).1 htrial
  exact hy.trans (by rw [ex])

theorem Escapes.move (h : Escapes B b C j) (ho : T.Oriented C b) (hl : Live B b)
    (hj : col b j ≠ 0) (t : Fin m → K) : Found T b C j t := by
  by_contra hn
  exact h.elim (fun h' => h' (primary_along ho hl hj hn))
    (fun h' => h' (secondary_along ho hl hj hn))

theorem BadAt.actual {J : Type} [Fintype J] {R : Matrix (Line m) J K} {u : Matrix J Unit K}
    (h : BadAt C (R*u) r j) : Exterior C (Forest.actual R) r j :=
  h.elim (fun h' => Or.inl (orient_witness h')) exterior_witness

end Rank2.Forest
