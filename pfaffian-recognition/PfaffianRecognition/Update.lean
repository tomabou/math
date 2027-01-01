import PfaffianRecognition.Factors

/-!
# Two marked edges require only degree two

The determinant update has size four. Its square root is quadratic in
weighted inverse entries. The two edges need not be vertex-disjoint.
-/
noncomputable section
set_option autoImplicit false
namespace Pfaffian
open BoundedRank BoundedRank.Algorithm

variable {n m : ℕ} {F : Type} [Field F] {G : Graph n m} {x : Point m F}

private def small (a b u v c d e f : F) : Mat 4 4 F :=
  !![a, 0, u*c, u*d; 0, a, -(u*e), -(u*f); -(v*f), -(v*d), b, 0; v*e, v*c, 0, b]

private def cubic (a b c d e f g h i : F) : F :=
  a*e*i - a*f*h - b*d*i + b*f*g + c*d*h - c*e*g

private lemma small_det (a b u v c d e f : F) :
    (small a b u v c d e f).det = (a*b+u*v*(c*f-d*e))^2 := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply]
  change (-1 : F)^0 * a * cubic a (-(u*e)) (-(u*f)) (-(v*d)) b 0 (v*c) 0 b +
    (-1)^1 * 0 * cubic 0 (-(u*e)) (-(u*f)) (-(v*f)) b 0 (v*e) 0 b +
    (-1)^2 * (u*c) * cubic 0 a (-(u*f)) (-(v*f)) (-(v*d)) 0 (v*e) (v*c) b +
    (-1)^3 * (u*d) * cubic 0 a (-(u*e)) (-(v*f)) (-(v*d)) b (v*e) (v*c) 0 = _
  unfold cubic
  ring

variable [CharP F 2]

private lemma four_det (A : Mat n n F) (hs : A.IsSymm) (hd : ∀ i, A i i = 0)
    (i j k l : Fin n) (u v : F) :
    (1 + rows ![j,i,l,k] ![u,u,v,v] * (A * cols (F := F) ![i,j,k,l])).det =
    ((1 + u * A j i) * (1 + v * A l k) +
      u*v*(A k j * A i l + A l j * A i k))^2 := by
  have t : (1 + rows ![j,i,l,k] ![u,u,v,v] * (A * cols (F := F) ![i,j,k,l])) =
      small (1 + u * A j i) (1 + v * A l k) u v (A k j) (A l j) (A i k) (A i l) := by
    ext r s
    rw [Matrix.add_apply, Matrix.one_apply, rows_mul_cols]
    fin_cases r <;> fin_cases s <;>
      simp [small,hd,CharTwo.neg_eq,hs.apply j i,hs.apply l k,hs.apply k j,hs.apply l j,
        hs.apply i k,hs.apply i l]
  rw [t,small_det,CharTwo.sub_eq_add]

omit [CharP F 2] in
private lemma factor_pair (h : Simple G) (e f : Fin m) (u v : F) :
    let i := (G e).1
    let j := (G e).2
    let k := (G f).1
    let l := (G f).2
    cols (F := F) ![i,j,k,l] * rows ![j,i,l,k] ![u,u,v,v] =
      u • edge G e + v • edge G f := by
  dsimp only
  ext r s
  rw [cols_mul_rows,Fin.sum_univ_four,Matrix.add_apply,← edge_ij h,← edge_ij h,add_assoc
    (_ + _)]
  rfl

/-- Linear and quadratic factors of the two marked determinants. -/
def singleTerm (G : Graph n m) (A : Mat n n F) (e : Fin m) (u : F) : F :=
  u * A (G e).2 (G e).1

def pairTerm (G : Graph n m) (A : Mat n n F) (e f : Fin m) (u v : F) : F :=
  singleTerm G A e u * singleTerm G A f v +
  ((u * A (G f).1 (G e).2) * (v * A (G e).1 (G f).2) +
   (u * A (G f).2 (G e).2) * (v * A (G e).1 (G f).1))

lemma det_pair (h : Simple G) (r : (tutte G x).det ≠ 0)
    (e f : Fin m) (u v : F) :
    let A := tutte G x
    (A + (u • edge G e + v • edge G f)).det =
      A.det * (1 + singleTerm G A⁻¹ e u + singleTerm G A⁻¹ f v +
        pairTerm G A⁻¹ e f u v)^2 := by
  dsimp only
  rw [← factor_pair h,det_update r,four_det _ (tutte_isSymm G x).inv (inv_diag h r)]
  unfold pairTerm singleTerm
  congr 2
  ring

lemma tutte_erase (G : Graph n m) (x : Point m F) (e : Fin m) :
    tutte G (erase e x) = tutte G x + x e • edge G e := by
  have t : erase e x = x + Pi.single e (x e) := by
    funext f
    by_cases a : f = e <;> simp [erase,a,CharTwo.add_self_eq_zero]
  rw [t,tutte_add,tutte_sum G (Pi.single _ _)]
  simp [Pi.single_apply,ite_smul]

lemma det_erase (h : Simple G) (r : (tutte G x).det ≠ 0) (e : Fin m) :
    (tutte G (erase e x)).det =
      (tutte G x).det * (1 + singleTerm G (tutte G x)⁻¹ e (x e))^2 := by
  rw [tutte_erase]
  simpa [pairTerm,singleTerm] using det_pair h r e e (x e) 0

lemma mark_formula (h : Simple G) (r : (tutte G x).det ≠ 0) (e : Fin m) :
    mark G e x = (tutte G x).det * (singleTerm G (tutte G x)⁻¹ e (x e))^2 := by
  rw [mark,det_erase h r,CharTwo.add_sq,one_pow,mul_add,mul_one,
    ← add_assoc,CharTwo.add_self_eq_zero,zero_add]

private lemma cancel_four (a b c d : F) :
    a + (a+b) + ((a+c) + (a+b+c+d)) = d := by
  calc
    _ = ((a+a)+(a+a)) + ((b+b)+(c+c)) + d := by ac_rfl
    _ = d := by simp [CharTwo.add_self_eq_zero]

lemma markBoth_formula (h : Simple G) (r : (tutte G x).det ≠ 0) {e f : Fin m} (ne : e ≠ f) :
    markBoth G e f x = (tutte G x).det *
      (pairTerm G (tutte G x)⁻¹ e f (x e) (x f))^2 := by
  have d : tutte G (erase e (erase f x)) =
      tutte G x + (x e • edge G e + x f • edge G f) := by
    rw [tutte_erase,tutte_erase,show erase f x e = x e from if_neg ne,add_assoc,
      add_comm (x f • edge G f)]
  rw [markBoth,mark,mark,det_erase h r,det_erase h r,d,det_pair h r]
  simp only [CharTwo.add_sq,one_pow,mul_add,mul_one]
  exact cancel_four _ _ _ _

/-- A single scalar times a square. Only true crossings need the two-edge formula. -/
theorem bad_formula (h : Simple G) (r : (tutte G x).det ≠ 0) (u : Bits m) :
    bad G u x = (tutte G x).det * (form G u 1
      (fun e => singleTerm G (tutte G x)⁻¹ e (x e))
      (fun e f => pairTerm G (tutte G x)⁻¹ e f (x e) (x f)))^2 := by
  rw [← form_square,← form_scale,one_pow,mul_one]
  simp only [bad,form,mark_formula h r]
  congr 1
  split
  · apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro f _
    split
    · rename_i a
      exact markBoth_formula h r a.ne
    · rfl
  · rfl

end Pfaffian
