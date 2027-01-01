import FastLDMI.MM.Quadrants

/-!
A four-call elimination algorithm. Each child sees one quadrant of the
latest residual, irrespective of the ranks of earlier quadrants. It is
therefore enough to bound four calls on a half-sized square and a constant
number of multiplications. All of these steps are expanded in the evaluator.
-/

namespace FastLDMI.MM.Schur

open Matrix Finset

variable {F : Type} [Field F] {n : ℕ}

def width : ℕ → ℕ
  | 0 => 1
  | h+1 => width h + width h

@[simp] theorem width_eq (h : ℕ) : width h = 2^h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [width, ih, pow_succ, mul_two]

/-- A child returns the generalized inverse of one residual block. -/
def visit (solve : Sq F n → Sq F n) (p q : Bool) (A G : Sq F (n+n)) :=
  let H := solve (cut p q (residual A G))
  update A G (insertBlock q p H)

/-- Scan the quadrants in row-major order. -/
def four (solve : Sq F n → Sq F n) (A : Sq F (n+n)) : Sq F (n+n) :=
  let U := visit solve false false A 0
  let V := visit solve false true A U
  let W := visit solve true false A V
  visit solve true true A W

variable {solve : Sq F n → Sq F n} {A G : Sq F (n+n)}

theorem visit_partial (hs : ∀ B, Profile B (solve B)) (p q : Bool) (g : Partial A G)
    (top : p = true → cut false q (residual A G) = 0)
    (left : q = true → cut p false (residual A G) = 0) :
    Partial A (visit solve p q A G) :=
  g.step ((hs _).toPartial.block top left)

theorem visit_zero (hs : ∀ B, Profile B (solve B)) (p q : Bool) (A G : Sq F (n+n)) :
    cut p q (residual A (visit solve p q A G)) = 0 := by
  rw [visit,cut_residual]
  exact (hs _).done

theorem visit_keep (p q u v : Bool)
    (old : cut u v (residual A G) = 0)
    (side : cut u q (residual A G) = 0 ∨ cut p v (residual A G) = 0) :
    cut u v (residual A (visit solve p q A G)) = 0 := by
  rw [visit,cut_residual,old]
  rcases side with h|h <;> simp [h]

theorem four_profile (hs : ∀ B, Profile B (solve B)) (A : Sq F (n+n)) :
    Profile A (four solve A) := by
  let U := visit solve false false A 0
  have pu : Partial A U :=
    visit_partial hs _ _ (.start _) (by simp) (by simp)
  have u00 : cut false false (residual A U) = 0 := visit_zero hs _ _ _ _
  let V := visit solve false true A U
  have pv : Partial A V := visit_partial hs _ _ pu (by simp) (fun _ => u00)
  have v00 : cut false false (residual A V) = 0 := visit_keep _ _ _ _ u00 (.inr u00)
  have v01 : cut false true (residual A V) = 0 := visit_zero hs _ _ _ _
  let W := visit solve true false A V
  have pw : Partial A W := visit_partial hs _ _ pv (fun _ => v00) (by simp)
  have w00 : cut false false (residual A W) = 0 := visit_keep _ _ _ _ v00 (.inl v00)
  have w01 : cut false true (residual A W) = 0 := visit_keep _ _ _ _ v01 (.inl v00)
  have w10 : cut true false (residual A W) = 0 := visit_zero hs _ _ _ _
  let Z := visit solve true true A W
  have pz : Partial A Z := visit_partial hs _ _ pw (fun _ => w01) (fun _ => w10)
  have z00 : cut false false (residual A Z) = 0 := visit_keep _ _ _ _ w00 (.inl w01)
  have z01 : cut false true (residual A Z) = 0 := visit_keep _ _ _ _ w01 (.inl w01)
  have z10 : cut true false (residual A Z) = 0 := visit_keep _ _ _ _ w10 (.inr w10)
  have z11 : cut true true (residual A Z) = 0 := visit_zero hs _ _ _ _
  refine ⟨pz,?_⟩
  change residual A Z = 0
  ext i j
  obtain ⟨p,i,rfl⟩ := halves i
  obtain ⟨q,j,rfl⟩ := halves j
  change cut p q (residual A Z) i j = (0 : F)
  cases p <;> cases q <;> simp only [z00,z01,z10,z11,Matrix.zero_apply]

def scalar (A : Sq F 1) : Sq F 1 := Matrix.of fun _ _ => (A 0 0)⁻¹

theorem scalar_front (A : Sq F 1) : Front A (scalar A) where
  tri i j h := ((Subsingleton.elim i j).not_lt h).elim
  choose i := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    by_cases h : A 0 0 = 0
    · left; simp [scalar,h]
    · right
      intro j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simp [Matrix.mul_apply, scalar, mul_inv_cancel₀ h]

theorem scalar_profile (A : Sq F 1) : Profile A (scalar A) where
  rows := scalar_front A
  cols := scalar_front Aᵀ
  done := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i
    subst j
    by_cases h : A 0 0 = 0
    · simp [residual, Matrix.mul_apply, h]
    · simp [residual, Matrix.mul_apply, scalar, mul_inv_cancel₀ h]

/-- Pure denotation. The evaluator uses exactly the same decomposition. -/
def inverse : (h : ℕ) → Sq F (width h) → Sq F (width h)
  | 0 => scalar
  | h+1 => four (inverse h)

theorem inverse_profile (h : ℕ) (A : Sq F (width h)) : Profile A (inverse h A) := by
  induction h with
  | zero => exact scalar_profile A
  | succ h ih => exact four_profile ih A

end FastLDMI.MM.Schur
