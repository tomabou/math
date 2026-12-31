import Algorithm

/-!
# Determinants on lines

The algorithm never expands a multivariate polynomial. A univariate degree
bound suffices both for joint nonvanishing and for the final grid search.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank.PIT
open Algorithm Polynomial

abbrev Batch (s m n : ℕ) (F : Type) := Fin s → F × Input m m n F

variable {F : Type} [Field F] {s m n k r d : ℕ}

def Admissible (d : ℕ) (p : Batch s m n F) : Prop :=
  ∀ j, Valid d (p j).2

def formal (p : Batch s m n F) : PencilRing (Fin n) F :=
  ∑ j, MvPolynomial.C (p j).1 * (pencilMatrix (p j).2.1 (p j).2.2).det

def vals (p : Batch s m n F) (x : Point n F) (j : Fin s) : F :=
  (atVal (p j).2 x).det

def total (p : Batch s m n F) (x : Point n F) : F :=
  ∑ j, (p j).1 * vals p x j

theorem eval_formal (p : Batch s m n F) (x : Point n F) :
    MvPolynomial.eval x (formal p) = total p x := by
  simp only [formal, total, vals, atVal, map_sum, map_mul, MvPolynomial.eval_C]
  apply Finset.sum_congr rfl
  intro i _
  rw [RingHom.map_det, ← pencil_at]
  rfl

theorem formal_iff [Infinite F] (p : Batch s m n F) :
    formal p = 0 ↔ ∀ x, total p x = 0 := by
  constructor
  · intro h x
    rw [← eval_formal, h, map_zero]
  · intro h
    exact MvPolynomial.funext fun x => (eval_formal p x).trans ((h x).trans (map_zero _).symm)

/-- A degree estimate on each affine line, in every direction. -/
def LineDeg (b : ℕ) (f : Point n F → F) : Prop :=
  ∀ z w : Point n F, ∃ q : F[X], q.natDegree ≤ b ∧ ∀ t : F, q.eval t = f (z + t • w)

theorem LineDeg.nonzero {f : Point n F → F} (h : LineDeg d f) :
    Along d (fun x => f x ≠ 0) := by
  intro z w c hc
  obtain ⟨q,deg,e⟩ := h z w
  exact (poly_nonzero q deg (c := c) (by rwa [e])).mono fun t a => by
    rwa [e] at a

theorem LineDeg.det {A : Point n F → Mat r r F}
    (h : ∀ i j, LineDeg d (fun x => A x i j)) :
    LineDeg (r*d) (fun x => (A x).det) := by
  intro z w
  choose q hq eq using fun i j => h i j z w
  let B := Matrix.of q
  refine ⟨B.det,?_,?_⟩
  · rw [Matrix.det_apply]
    apply natDegree_sum_le_of_forall_le
    intro σ _
    have b : (∏ i, B (σ i) i).natDegree ≤ r*d := by
      apply (natDegree_prod_le _ _).trans
      simpa only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
        Finset.sum_le_card_nsmul Finset.univ (fun i => (B (σ i) i).natDegree) d
          (fun i _ => hq (σ i) i)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with a | a <;> simpa [a] using b
  · intro t
    change evalRingHom t B.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact eq i j t

/-- Joint nonvanishing by moving between two witnesses on a line. -/
theorem meet [Infinite F] {P Q : Point n F → Prop}
    (hp : Along d P) (hq : Along k Q) (p : ∃ x, P x) (q : ∃ x, Q x) :
    ∃ x, P x ∧ Q x := by
  obtain ⟨x,hx⟩ := p
  obtain ⟨y,hy⟩ := q
  obtain ⟨t,ht⟩ := ((hp x (y-x) 0 (by simpa using hx)).and
    (hq x (y-x) 1 (by simpa using hy))).exists_good
  exact ⟨_,ht⟩

theorem simultaneous [Infinite F] {ι : Type} [Fintype ι]
    {P : ι → Point n F → Prop} (h : ∀ i, Along d (P i))
    (e : ∀ i, ∃ x, P i x) : ∃ x, ∀ i, P i x := by
  classical
  suffices aux : ∀ t : Finset ι, ∃ x, ∀ i ∈ t, P i x by
    simpa using aux Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i t _ ih =>
    have a := Along.finite (R := fun j x => j ∈ t → P j x)
      (fun j => Along.imp (j ∈ t) (h j))
    obtain ⟨x,u,v⟩ := meet a (h i) ih (e i)
    exact ⟨x, fun j hj => (Finset.mem_insert.mp hj).elim (fun e => e.symm ▸ v) (u j)⟩

theorem det_line (p : Input m m n F) : LineDeg m (fun x => (atVal p x).det) := by
  suffices h : ∀ i j, LineDeg 1 (fun x => atVal p x i j) by
    simpa only [Nat.mul_one] using LineDeg.det (A := atVal p) h
  intro i j z w
  let b := ∑ l, w l • p.2 l
  refine ⟨C (atVal p z i j) + X * C (b i j),?_,?_⟩
  · exact (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
  · intro t
    have e : atVal p (z + t • w) = atVal p z + t • b := by
      rw [Algorithm.eval_add]
      simp only [value, b, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, mul_smul]
    simp [e,Matrix.smul_apply,smul_eq_mul]
    exact mul_comm _ _

theorem total_line (p : Batch s m n F) : LineDeg m (total p) := by
  intro z w
  choose q hq eq using fun j => det_line (p j).2 z w
  refine ⟨∑ j, C (p j).1 * q j,?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro j _
    exact natDegree_mul_le.trans (by simpa using hq j)
  · intro t
    change evalRingHom t _ = _
    simp only [map_sum, map_mul, coe_evalRingHom, eval_C, eq, total, vals]

theorem translate_deg {f : Point n F → F} (h : LineDeg d f) (a : Point n F) :
    LineDeg d (fun x => f (x + a)) := by
  intro z w
  obtain ⟨q,b,e⟩ := h (z+a) w
  exact ⟨q,b,fun t => (e t).trans (congrArg f (add_right_comm z a _))⟩

/-- A fixed linear combination of the individual rank witnesses. -/
def mix (a : Fin s → Point n F) (u : Point s F) : Point n F :=
  fun i => ∑ j, u j * a j i

theorem mix_single (a : Fin s → Point n F) (j : Fin s) :
    mix a (Pi.single j 1) = a j := by
  funext i
  simp [mix,Pi.single_apply,ite_mul]

theorem mix_deg {f : Point n F → F} (h : LineDeg d f) (a : Fin s → Point n F) :
    LineDeg d (fun x => f (mix a x)) := by
  intro z w
  obtain ⟨q,b,e⟩ := h (mix a z) (mix a w)
  refine ⟨q,b,fun t => (e t).trans (congrArg f ?_)⟩
  funext i
  simp only [mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,add_mul,
    Finset.sum_add_distrib,mul_assoc]

end BoundedRank.PIT
