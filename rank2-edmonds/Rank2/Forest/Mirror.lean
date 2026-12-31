import Rank2.Forest.Variation

/-!
# A crossing two-point restriction

If the exterior input column keeps its common multiplier even after
a tree vertex moves, the first derivative of the difference has a
common multiplier too. This handles a two-point probe with one point
in the tree and one outside.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Pencil Transfer

variable {m : ℕ} {K : Type} [Field K] {B : Support m} {T : Tree B}
    {C : Mid m K} {b : Right m K} {r s j : Fin m} {t : Fin m → K}

theorem Live.atOne (hl : Live B b) (C : Mid m K) (t : Fin m → K) (s : Fin m) :
    Live B (newB C b t s) :=
  fun i hi => MatAt.ne_zero (fun p q => ((col_first C b t s i) p q).value) (hl i hi)

theorem Tree.Oriented.atOne (ho : T.Oriented C b) (t : Fin m → K) (s : Fin m) :
    T.Oriented (newC C t s) (newB C b t s) :=
  fun i hi hn =>
    ⟨(primary_first C b t _ s i).value.ne_zero (ho i hi hn).1,
     (primary_first C b t i s _).value.ne_zero (ho i hi hn).2⟩

theorem col_atOne (hj : col b j ≠ 0) (C : Mid m K) (t : Fin m → K) (s : Fin m) :
    col (newB C b t s) j ≠ 0 :=
  MatAt.ne_zero (fun p q => ((col_first C b t s j) p q).value) hj

def offsetVec (C : Mid m K) (b : Right m K) (t : Fin m → K)
    (r s j : Fin m) (z : K) :=
  block (newC C t s) r j * col (newB C b t s) j -
    liftHom m K z • col (newB C b t s) r

theorem offset_first {z : K}
    (hr : block C r j * col b j = z • col b r)
    (hs : block C s j * col b j = z • col b s) :
    MatrixFirst t (dx t s) (offsetVec C b t r s j z) 0
      (block C r j * (block C j s * col b s)) := by
  have h := (block_first C t s r j).mul (col_first C b t s j)
  rw [hr,Matrix.mul_assoc (block C r s),hs,Matrix.mul_smul] at h
  intro p q
  have he := (h p q).sub ((First.const t (dx t s) z).mul (col_first C b t s r p q))
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,zero_mul,zero_add,
    sub_self,add_sub_cancel_left] at he
  exact he

theorem mirror_along {z : K}
    (hl : Live B b) (hs : B s = true)
    (hz : ∀ i, B i = true → block C i j * col b j = z • col b i)
    (hnew : Along B (newB C b t s) (newC C t s) j (col (newB C b t s) j))
    (hr : B r = true) :
    Along B b C j (block C j s * col b s) := by
  obtain ⟨y,hy⟩ := hnew
  obtain ⟨q,hq⟩ := vec_pivot (hl r hr)
  let u := (block C r j * (block C j s * col b s)) q ()
  refine ⟨u / col b r q (),?_⟩
  intro i hi
  have e (k : Fin m) (hk : B k = true) :
      offsetVec C b t k s j z = (y - liftHom m K z) • col (newB C b t s) k := by
    rw [offsetVec,hy k hk,sub_smul]
  ext p ⟨⟩
  have hv :
      offsetVec C b t i s j z p () * col (newB C b t s) r q () -
      offsetVec C b t r s j z q () * col (newB C b t s) i p () = 0 := by
    rw [e i hi,e r hr,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  have f := ((offset_first (t := t) (hz i hi) (hz s hs) p ()).mul
    (col_first C b t s r q ())).sub
      ((offset_first (t := t) (hz r hr) (hz s hs) q ()).mul (col_first C b t s i p ()))
  have he := f.test (dx_ne t s) hv
  simp only [Matrix.zero_apply,zero_mul,add_zero,sub_eq_zero] at he
  rw [Matrix.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hq]
  exact he

/-- A determinant exposed either from the current point, or after
first taking a step at s. In the second case the field is extended
by the symbolic displacement at s. -/
def Exposes (T : Tree B) (b : Right m K) (C : Mid m K) (j s : Fin m) (t : Fin m → K) :=
  Found T b C j t ∨ Found T (newB C b t s) (newC C t s) j 0

theorem crossing_along (ho : T.Oriented C b) (hl : Live B b) (hj : col b j ≠ 0)
    (hs : B s = true) (h : ¬Exposes T b C j s t) :
    Along B b C j (block C j s * col b s) := by
  have h₁ : ¬Found T b C j t := fun e => h (Or.inl e)
  have h₂ : ¬Found T (newB C b t s) (newC C t s) j 0 := fun e => h (Or.inr e)
  obtain ⟨z,hz⟩ := primary_along ho hl hj h₁
  exact mirror_along hl hs hz
    (primary_along (ho.atOne t s) (hl.atOne C t s) (col_atOne hj C t s) h₂) hs

end Rank2.Forest
