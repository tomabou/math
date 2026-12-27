import Main

/-!
# Regression examples for fixed coefficient rank

The first example distinguishes formal rank from the largest rank seen
on a finite field. Other checks cover empty shapes and step counts.
The corollaries treat a bound on the answer and the binary input width.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank.Examples
open Algorithm

/-- The pencil is diag(x, x − 1) over the field with two elements. -/
def A : Mat 2 2 (ZMod 2) := Matrix.diagonal (fun i => if i = 0 then 0 else -1)
def B : Coeff 2 2 1 (ZMod 2) := fun _ => 1

theorem determinant :
    (pencilMatrix A B).det = MvPolynomial.X 0 * (MvPolynomial.X 0 - 1) := by
  simp [Matrix.det_fin_two,pencilMatrix,A,B,smul_eq_mul]
  -- Coercing coefficients into the polynomial ring preserves −1 = 1.
  have e : -(1 : ZMod 2) = 1 := by decide
  have m : -(1 : PencilRing (Fin 1) (ZMod 2)) = 1 := by
    simpa only [map_neg,map_one] using congrArg (MvPolynomial.C (σ := Fin 1)) e
  rw [sub_eq_add_neg,m,add_comm]

/-- Both possible substitutions make the determinant vanish. -/
theorem all_points_singular (x : Fin 1 → ZMod 2) : (value A B x).rank ≤ 1 := by
  have hz : ∀ y : ZMod 2, y * (y - 1) = 0 := by decide
  have hd : (value A B x).det = 0 := by
    rw [← pencil_at]
    change ((MvPolynomial.eval x).mapMatrix (pencilMatrix A B)).det = 0
    rw [← RingHom.map_det,determinant]
    simp [hz]
  have ne := mt (rankDet (value A B x)).mp (not_not.mpr hd)
  rw [Fintype.card_fin] at ne
  have := Matrix.rank_le_width (value A B x)
  omega

/-- The two factors are nonzero as polynomials. Their product stays
nonzero in the fraction field. -/
theorem formal_rank : commRank (pencilMatrix A B) = 2 := by
  have hx : (MvPolynomial.X 0 : PencilRing (Fin 1) (ZMod 2)) - 1 ≠ 0 := by
    intro h
    simpa using congrArg (MvPolynomial.eval (0 : Fin 1 → ZMod 2)) h
  unfold commRank
  refine Eq.trans ((rankDet _).mpr ?_) (Fintype.card_fin 2)
  let f := algebraMap (PencilRing (Fin 1) (ZMod 2)) (RF (Fin 1) (ZMod 2))
  change (f.mapMatrix (pencilMatrix A B)).det ≠ 0
  rw [← RingHom.map_det,determinant]
  intro h
  exact mul_ne_zero (MvPolynomial.X_ne_zero _) hx
    (IsFractionRing.injective _ _ (h.trans (map_zero f).symm))

/-- Specialize the main theorem at coefficient rank bound two. The same
polynomial bounds the program on every shape and the run on this input.
The numerical rank of each substitution is strictly below its output. -/
theorem finite_field_run :
    ∃ (s : Budget 2) (L : ℕ) (T : Polynomial ℕ), Covers s 1 L ∧
      (∀ (K : Type) [Field K] (r c n : ℕ),
        (fieldProgram s L K r c n).work ≤ T.eval (r+c+n)) ∧
      let z := runField (fieldProgram s L (ZMod 2) 2 2 1) (A,B)
      z.value = 2 ∧ z.steps ≤ T.eval 5 ∧ ∀ x, (value A B x).rank < z.value := by
  obtain ⟨s,L,T,_,_,_,_,_,cover,rfl,_,_,_,bounds,run,_⟩ := fixed_coefficient_rank 2
  obtain ⟨z,⟨e,time,_,ok⟩,_⟩ := run (ZMod 2) 2 2 1 A B
  have answer := (ok (fun i => Matrix.rank_le_width (B i))).trans formal_rank
  refine ⟨s,L,T,cover,fun K _ r c n => (bounds.1 K r c n).2,?_⟩
  rw [e]
  exact ⟨answer,(Nat.le_add_left _ _).trans time,fun x => (Nat.lt_succ_of_le (all_points_singular x)).trans_eq answer.symm⟩

/-- Empty row sets are allowed over every field, even with variables. -/
theorem no_rows {K : Type} [Field K] {c n d L : ℕ} {s : Budget d}
    (cover : Covers s 1 L) (p : Input 0 c n K) :
    (runField (fieldProgram s L K 0 c n) p).value = 0 := by
  have valid : Valid d p := fun i => (Matrix.rank_le_height (p.2 i)).trans (Nat.zero_le _)
  rw [runField_correct cover valid]
  exact Nat.eq_zero_of_le_zero (Matrix.rank_le_height _)

/-- Compare an input address with each of the two table addresses.
One initialization plus two iterations at five steps apiece gives eleven
steps. Each iteration pays two for comparison, one for the index and two
for loop control and writing the result. The syntax bound sets aside
one extra iteration, so it is 15. -/
theorem table_cost :
    let p : Code ℚ (Fin 2) (Fin 2 → Bool) := .tab .eqIndex
    let z := runField p 0
    z.value 0 = true ∧ z.value 1 = false ∧ z.steps = 11 ∧ p.work = 15 := by
  refine ⟨rfl,rfl,?_,?_⟩
  · change 1 + (∑ _ : Fin 2, (2+1+2 : ℕ)) = 11
    simp
  · simp [Code.work]

/-- A preliminary calculation charges for reading an operand even if
the result is zero. The largest counter read is eight. The three
expressions and the two pair constructions cost 10 + 4 + 4 + 2. -/
theorem header_example :
    let t : Header.Triple Dim := ⟨.mul .rows .cols, .add .vars (.lit 1), .mul (.lit 0) .bits⟩
    t.run ⟨2,3,4,8⟩ = ⟨(6,5,0),20,8⟩ := by
  rfl

/-!
## If an upper bound on the answer is available

This corollary explains why the hypothesis on the variable
coefficients also covers an upper bound on the formal rank of the
whole pencil. The converse fails, even when all coefficients have rank one.
-/

open Polynomial

variable {K : Type} [Field K] {r c n d : ℕ}

/-- A nonvanishing minor of a variable coefficient is the top coefficient
of the corresponding minor of a univariate specialization of the pencil. -/
theorem coefficient_le_rank (p : Input r c n K) (i : Fin n) : (p.2 i).rank ≤ target p := by
  obtain ⟨a,b,ne⟩ := minorOfRank (p.2 i) _ rfl
  let f := MvPolynomial.eval₂Hom (C : K →+* K[X]) (fun j => if i = j then X else 0)
  let M := (pencilMatrix p.1 p.2).submatrix a b
  have e : f.mapMatrix M = (X : K[X]) • ((p.2 i).submatrix a b).map C +
      (p.1.submatrix a b).map C := by
    ext u v : 1
    simp [M,f,pencilMatrix,Matrix.sum_apply,Matrix.map_apply,smul_eq_mul,ite_mul,add_comm]
  have h : M.det ≠ 0 := by
    intro hz
    have t := congrArg f hz
    rw [RingHom.map_det,e,map_zero] at t
    apply ne
    rw [← coeff_det_X_add_C_card _ (p.1.submatrix a b),t,coeff_zero]
  let g := algebraMap (PencilRing (Fin n) K) (RF (Fin n) K)
  have z : g M.det ≠ 0 :=
    fun u => h (IsFractionRing.injective _ _ (u.trans (map_zero g).symm))
  rw [RingHom.map_det] at z
  exact minorBound _ (a := a) (b := b) z

theorem valid_of_upper_bound {p : Input r c n K} (h : target p ≤ d) : Valid d p :=
  fun i => (coefficient_le_rank p i).trans h

/-- The same program works unchanged whenever its answer is at most d. -/
theorem run_of_upper_bound {L : ℕ} {s : Budget d} (cover : Covers s 1 L)
    {p : Input r c n K} (h : target p ≤ d) :
    (runField (fieldProgram s L K r c n) p).value = target p :=
  runField_correct cover (valid_of_upper_bound h)

/-! ## The binary statement at the actual maximum input length -/

/-- The maximum bit length over all cells, zero for an empty matrix.
The index none denotes the constant coefficient. -/
def inputWidth (p : Input r c n ℚ) : ℕ :=
  Finset.univ.sup fun k : Option (Fin n) × Fin r × Fin c =>
    ratBits (k.1.elim p.1 p.2 k.2.1 k.2.2)

theorem inputWidth_ok (p : Input r c n ℚ) : InputBits (inputWidth p) p := by
  have h (k : Option (Fin n) × Fin r × Fin c) :
      ratBits (k.1.elim p.1 p.2 k.2.1 k.2.2) ≤ inputWidth p :=
    Finset.le_sup (f := fun a => ratBits (a.1.elim p.1 p.2 a.2.1 a.2.2)) (Finset.mem_univ k)
  exact ⟨fun i j => h (none,i,j),fun k i j => h (some k,i,j)⟩

/-- Every rational input has an admissible binary encoding. No prior
bound on the dimensions or the input precision is needed. -/
theorem binary_every_input (d : ℕ) :
    ∃ (bin : BinaryAlgorithm) (plan : Header.Plan) (P : Polynomial ℕ),
      ∀ r c n (p : Input r c n ℚ), Valid d p →
        let w := inputWidth p
        let z := runField (bin r c n w) (Binary.Input.input w p)
        z.value = target p ∧ (plan.binaryRun r c n w).steps + z.steps ≤ P.eval (r+c+n+w) ∧
          (bin r c n w).NoField := by
  obtain ⟨_,_,_,P,plan,_,_,bin,_,_,_,_,_,bounds,_,qq⟩ := fixed_coefficient_rank d
  refine ⟨bin,plan,P,?_⟩
  intro r c n p valid
  obtain ⟨z,⟨_,_,_,ok,bits⟩,_⟩ := qq r c n p.1 p.2
  obtain ⟨y,⟨e,v,t,_⟩,_⟩ := (bits (inputWidth p) (inputWidth_ok p)).2
  dsimp only
  rw [e]
  exact ⟨v.trans (ok valid),t,(bounds.2.2 r c n _).2⟩

end BoundedRank.Examples
