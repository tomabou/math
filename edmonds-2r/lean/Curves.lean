import Lines

/-! # Effective univariate degree bounds

Unlike the cofinite arguments in Lines.lean, these bounds specify how
large the finite evaluation set in each search must be. -/
open Polynomial
set_option autoImplicit false
noncomputable section
namespace SymbolicRank

def ExceptAtMost {A : Type*} (d : ℕ) (P : A → Prop) :=
  ∃ s : Finset A, s.card ≤ d ∧ ∀ t, t ∉ s → P t

namespace ExceptAtMost
variable {A : Type*} {P Q : A → Prop} {d e : ℕ}

theorem mono (h : ExceptAtMost d P) (imp : ∀ t, P t → Q t) : ExceptAtMost d Q := by
  obtain ⟨s,le,h⟩ := h
  exact ⟨s,le,fun t ht => imp t (h t ht)⟩

theorem widen (h : ExceptAtMost d P) (le : d ≤ e) : ExceptAtMost e P := by
  obtain ⟨s,l,h⟩ := h
  exact ⟨s,l.trans le,h⟩

theorem all (h : ∀ t, P t) : ExceptAtMost d P :=
  ⟨∅,Nat.zero_le _,fun t _ => h t⟩

theorem and (h : ExceptAtMost d P) (k : ExceptAtMost e Q) :
    ExceptAtMost (d+e) (fun t => P t ∧ Q t) := by
  classical
  obtain ⟨s,hs,h⟩ := h
  obtain ⟨t,ht,k⟩ := k
  refine ⟨s ∪ t,(Finset.card_union_le _ _).trans (Nat.add_le_add hs ht),?_⟩
  intro u nu
  exact ⟨h u (fun hu => nu (Finset.mem_union.mpr (Or.inl hu))),
    k u (fun hu => nu (Finset.mem_union.mpr (Or.inr hu)))⟩

theorem finite {I : Type*} [Fintype I] {R : I → A → Prop}
    (h : ∀ i, ExceptAtMost d (R i)) :
    ExceptAtMost (Fintype.card I * d) (fun t => ∀ i, R i t) := by
  classical
  suffices aux : ∀ s : Finset I, ExceptAtMost (s.card * d) (fun t => ∀ i ∈ s, R i t) by
    simpa using aux Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact all (by simp)
  | @insert i s ni ih =>
    rw [Finset.card_insert_of_notMem ni, Nat.succ_mul]
    exact (ih.and (h i)).mono fun t ht j hj =>
      (Finset.mem_insert.mp hj).elim (fun e => e.symm ▸ ht.2) (ht.1 j)

theorem find (h : ExceptAtMost d P) {grid : Finset A} (big : d < grid.card) :
    ∃ t ∈ grid, P t := by
  obtain ⟨s,le,h⟩ := h
  obtain ⟨t,ht,nt⟩ := Finset.exists_mem_notMem_of_card_lt_card (le.trans_lt big)
  exact ⟨t,ht,h t nt⟩

theorem ne (a : A) : ExceptAtMost 1 (fun t => t ≠ a) :=
  ⟨{a},by simp,by simp⟩

end ExceptAtMost

variable {F M N : Type*} [Field F] [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] {d r : ℕ}

/-- Polynomial curves in any module, with a uniform degree bound. -/
inductive Curve : ℕ → (F → M) → Prop where
  | const (a : M) : Curve 0 (fun _ => a)
  | add {n : ℕ} {g h : F → M} : Curve n g → Curve n h → Curve n (fun t => g t + h t)
  | scale {n m : ℕ} {g : F → M} (p : F[X]) :
      p.natDegree ≤ n → Curve m g → Curve (n+m) (fun t => p.eval t • g t)
  | widen {n m : ℕ} {g : F → M} : Curve n g → n ≤ m → Curve m g

namespace Curve

theorem fixed (a : M) : Curve d (fun _ : F => a) := (const a).widen (Nat.zero_le _)

theorem map (f : M →ₗ[F] N) {g : F → M} (hg : Curve d g) :
    Curve d (fun t => f (g t)) := by
  induction hg with
  | const _ => exact const _
  | add _ _ ih jh => simp_rw [map_add]; exact ih.add jh
  | scale p hp _ ih => simp_rw [map_smul]; exact scale p hp ih
  | widen _ le ih => exact ih.widen le

theorem apply {A : F → M →ₗ[F] N} {g : F → M} (hA : Curve d A) (hg : Curve r g) :
    Curve (d+r) (fun t => A t (g t)) := by
  induction hA with
  | const a => simpa only [zero_add] using map a hg
  | add _ _ ih jh => exact ih.add jh
  | scale p hp _ ih =>
    rw [Nat.add_assoc]
    exact scale p hp ih
  | widen _ le ih => exact ih.widen (Nat.add_le_add_right le _)

theorem mul {R : Type*} [Ring R] [Algebra F R] {g h : F → R}
    (hg : Curve d g) (hh : Curve r h) : Curve (d+r) (fun t => g t * h t) :=
  (map (LinearMap.mul F R) hg).apply hh

theorem sum {I : Type*} [Fintype I] {A : I → F → M} (hA : ∀ i, Curve d (A i)) :
    Curve d (fun t => ∑ i, A i t) := by
  classical
  suffices ∀ s : Finset I, Curve d (fun t => ∑ i ∈ s, A i t) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (fixed (F := F) (d := d) (0 : M))
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hA a).add ih

theorem poly {p : F[X]} (deg : p.natDegree ≤ d) : Curve d (fun t => p.eval t) := by
  simpa [smul_eq_mul] using scale p deg (const (1 : F))

theorem affine (u v : M) : Curve 1 (fun t : F => u + t • v) := by
  have l : Curve 1 (fun t : F => t • v) := by
    simpa using scale (X : F[X]) (n := 1) (by simp) (const v)
  exact (fixed _).add l

theorem scalar {g : F → F} (h : Curve d g) :
    ∃ p : F[X], p.natDegree ≤ d ∧ ∀ t, g t = p.eval t := by
  induction h with
  | const a => exact ⟨C a,by simp,by simp⟩
  | add _ _ ih jh =>
    obtain ⟨p,u,hu⟩ := ih
    obtain ⟨q,v,hv⟩ := jh
    exact ⟨p+q,(natDegree_add_le _ _).trans (max_le u v),by simp [hu,hv]⟩
  | scale p hp _ ih =>
    obtain ⟨q,v,hv⟩ := ih
    exact ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp v),by simp [hv,smul_eq_mul]⟩
  | widen _ le ih =>
    obtain ⟨p,u,hu⟩ := ih
    exact ⟨p,u.trans le,hu⟩

theorem nz {g : F → M} (h : Curve d g) {c : F} (hc : g c ≠ 0) :
    ExceptAtMost d (fun t => g t ≠ 0) := by
  classical
  obtain ⟨a,ha⟩ := Module.Projective.exists_dual_ne_zero F hc
  obtain ⟨p,le,hp⟩ := (map a h).scalar
  have n : p ≠ 0 := by
    intro e
    apply ha
    rw [hp,e,eval_zero]
  refine ⟨p.roots.toFinset,
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans le),?_⟩
  intro t nt z
  apply nt
  rw [Multiset.mem_toFinset,mem_roots n,IsRoot.def,← hp,z,map_zero]

end Curve

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem detDegree (A : Matrix J J F[X]) (deg : ∀ i j, (A i j).natDegree ≤ 1) :
    A.det.natDegree ≤ Fintype.card J := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  have h := natDegree_prod_le Finset.univ (fun i => A (σ i) i)
  have b : (∏ i, A (σ i) i).natDegree ≤ Fintype.card J := by
    apply h.trans
    simpa using (Finset.sum_le_card_nsmul Finset.univ
      (fun i => (A (σ i) i).natDegree) 1 (fun i _ => deg _ _))
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with a|a <;> simpa [a] using b

theorem adjDegree (A : Matrix J J F[X]) (deg : ∀ i j, (A i j).natDegree ≤ 1)
    (i j : J) : (A.adjugate i j).natDegree ≤ Fintype.card J := by
  rw [Matrix.adjugate_apply]
  apply detDegree
  intro k l
  by_cases eq : k = j
  · subst k
    rw [Matrix.updateRow_self,Pi.single_apply]
    split <;> simp
  · rw [Matrix.updateRow_ne eq]
    exact deg k l

theorem matrixCurve (A : Matrix J J F[X]) (deg : ∀ i j, (A i j).natDegree ≤ d) :
    Curve d (fun t => (evalRingHom t).mapMatrix A) := by
  have entry (i j : J) : Curve d (fun t => Matrix.single i j ((A i j).eval t)) :=
    Curve.map (Matrix.singleLinearMap F i j) (Curve.poly (deg i j))
  have h := Curve.sum (fun i => Curve.sum (entry i))
  have eq : (fun t => (evalRingHom t).mapMatrix A) =
      fun t => ∑ i, ∑ j, Matrix.single i j ((A i j).eval t) := by
    funext t
    exact Matrix.matrix_eq_sum_single _
  rw [eq]
  exact h

/-- The numerator and the common denominator of the inverse along
an affine line have degree at most the dimension. -/
theorem curveInverse [FiniteDimensional F M] (A B : Module.End F M) :
    ∃ (g : F → F) (U : F → Module.End F M),
    Curve (Module.finrank F M) g ∧ Curve (Module.finrank F M) U ∧
    (∀ t, IsUnit (A + t • B) ↔ g t ≠ 0) ∧
    (∀ t, IsUnit (A + t • B) → U t = g t • Ring.inverse (A + t • B)) := by
  classical
  let ι := Fin (Module.finrank F M)
  let E : Module.End F M ≃ₐ[F] Matrix ι ι F :=
    LinearMap.toMatrixAlgEquiv (Module.finBasis F M)
  let P : Matrix ι ι F[X] :=
    Matrix.of (fun i j => C (E A i j) + X * C (E B i j))
  have evalP (t : F) : (evalRingHom t).mapMatrix P = E (A + t • B) := by
    ext i j
    simp [P, RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul]
    exact mul_comm _ _
  have unitP (t : F) : IsUnit (A + t • B) ↔ P.det.eval t ≠ 0 := by
    rw [← isUnit_map_iff E, ← evalP, Matrix.isUnit_iff_isUnit_det,
      ← RingHom.map_det, coe_evalRingHom, isUnit_iff_ne_zero]
  have dp (i j : ι) : (P i j).natDegree ≤ 1 := by
    simp only [P, Matrix.of_apply]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · simp
    · apply natDegree_mul_le.trans
      simp
  have dd : Curve (Module.finrank F M) (fun t => P.det.eval t) := by
    apply Curve.poly
    simpa [ι] using detDegree P dp
  have du := Curve.map E.symm.toLinearMap (matrixCurve P.adjugate (adjDegree P dp))
  rw [show Fintype.card ι = Module.finrank F M by simp [ι]] at du
  refine ⟨_,_,dd,du,unitP,?_⟩
  intro t ok
  rw [AlgEquiv.toLinearMap_apply]
  apply (IsUnit.mul_right_inj ok).mp
  rw [mul_smul_comm, Ring.mul_inverse_cancel _ ok]
  apply E.injective
  rw [map_mul,AlgEquiv.apply_symm_apply,← evalP,RingHom.map_adjugate,
    Matrix.mul_adjugate,← RingHom.map_det,coe_evalRingHom,map_smul,map_one]

end SymbolicRank

