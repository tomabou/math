import Blocks
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Finite
open Polynomial Filter
open scoped BigOperators

/-! # Regularity along a line

The type of a vector, a functional, or a linear operator is allowed as
range. A rational expression regular at a specified point stays nonzero
off a finite exceptional set whenever it is nonzero at that point.
-/
set_option autoImplicit false
noncomputable section
namespace SymbolicRank

variable {F : Type*} [Field F]

def RAt (c : F) (g : F → F) : Prop :=
  ∃ p q : F[X], q.eval c ≠ 0 ∧ g c * q.eval c = p.eval c ∧
    ∀ᶠ t in cofinite, g t * q.eval t = p.eval t

namespace RAt

variable {c : F} {g h : F → F}

theorem poly (p : F[X]) : RAt c (fun t => p.eval t) :=
  ⟨p, 1, by simp, by simp, by simp⟩

theorem scalar (a : F) : RAt c (fun _ => a) := by
  simpa using (poly (c := c) (C a))

theorem param : RAt c (fun t => t) := by
  simpa using (poly (c := c) X)

theorem add (hg : RAt c g) (hh : RAt c h) : RAt c (fun t => g t + h t) := by
  obtain ⟨p, q, hq, eq, eg⟩ := hg
  obtain ⟨r, s, hs, es, eh⟩ := hh
  have step (t : F) (u : g t * q.eval t = p.eval t) (v : h t * s.eval t = r.eval t) :
      (g t + h t) * (q*s).eval t = (p*s + q*r).eval t := by
    simp only [eval_add, eval_mul, ← u, ← v]
    ring
  exact ⟨p*s+q*r, q*s, by rw [eval_mul]; exact mul_ne_zero hq hs, step c eq es,
    (eg.and eh).mono fun t he => step t he.1 he.2⟩

theorem mul (hg : RAt c g) (hh : RAt c h) : RAt c (fun t => g t * h t) := by
  obtain ⟨p, q, hq, eq, eg⟩ := hg
  obtain ⟨r, s, hs, es, eh⟩ := hh
  have step (t : F) (u : g t * q.eval t = p.eval t) (v : h t * s.eval t = r.eval t) :
      g t * h t * (q*s).eval t = (p*r).eval t := by
    simp only [eval_mul, ← u, ← v]
    ring
  exact ⟨p*r, q*s, by rw [eval_mul]; exact mul_ne_zero hq hs, step c eq es,
    (eg.and eh).mono fun t he => step t he.1 he.2⟩

theorem polyNZ {p : F[X]} (hz : p.eval c ≠ 0) :
    ∀ᶠ t in cofinite, p.eval t ≠ 0 := by
  have hp : p ≠ 0 := fun h => by simp [h] at hz
  simpa only [IsRoot.def, ne_eq, Set.mem_setOf_eq] using
    (finite_setOf_isRoot hp).eventually_cofinite_notMem

theorem nz (hg : RAt c g) (hc : g c ≠ 0) : ∀ᶠ t in cofinite, g t ≠ 0 := by
  obtain ⟨p, q, hq, eq, eg⟩ := hg
  have hp : p.eval c ≠ 0 := eq ▸ mul_ne_zero hc hq
  filter_upwards [eg, polyNZ hp] with t ht ht'
  exact fun h => ht' (by rw [← ht, h, zero_mul])

theorem inv (hg : RAt c g) (hc : g c ≠ 0) : RAt c (fun t => (g t)⁻¹) := by
  have eg' := hg.nz hc
  obtain ⟨p, q, hq, eq, eg⟩ := hg
  refine ⟨q, p, eq ▸ mul_ne_zero hc hq, ?_, ?_⟩
  · rw [← eq, inv_mul_cancel_left₀ hc]
  · filter_upwards [eg, eg'] with t ht ht'
    rw [← ht, inv_mul_cancel_left₀ ht']

end RAt

variable {M L P : Type*} [AddCommGroup M] [Module F M]
    [AddCommGroup L] [Module F L] [AddCommGroup P] [Module F P]

inductive Line (c : F) : (F → M) → Prop where
  | const (a : M) : Line c (fun _ => a)
  | add {g h : F → M} : Line c g → Line c h → Line c (fun t => g t + h t)
  | scale {s : F → F} {g : F → M} :
      RAt c s → Line c g → Line c (fun t => s t • g t)
  | same {g h : F → M} : Line c g → g c = h c → (∀ᶠ t in cofinite, g t = h t) →
      Line c h

namespace Line
variable {c : F}

theorem map (A : M →ₗ[F] L) {g : F → M} (hg : Line c g) :
    Line c (fun t => A (g t)) := by
  induction hg with
  | const a => exact const _
  | add _ _ ih jk => simp_rw [map_add]; exact ih.add jk
  | scale hs _ ih => simp_rw [map_smul]; exact scale hs ih
  | same _ eq ev ih =>
    exact ih.same (congrArg A eq) (ev.mono fun _ ht => congrArg A ht)

theorem toRat {g : F → F} (hg : Line c g) : RAt c g := by
  induction hg with
  | const a => exact RAt.scalar _
  | add _ _ ih jk => exact ih.add jk
  | scale hs _ ih => exact hs.mul ih
  | same _ eq ev ih =>
    obtain ⟨p,q,hq,he,ee⟩ := ih
    refine ⟨p,q,hq, ?_, ?_⟩
    · rwa [← eq]
    · filter_upwards [ev, ee] with t ht ht'
      rwa [← ht]

theorem ofRat {g : F → F} (hg : RAt c g) : Line c g := by
  simpa [smul_eq_mul] using (scale hg (const (1 : F)))

theorem nz {g : F → M} (hg : Line c g) (hc : g c ≠ 0) :
    ∀ᶠ t in cofinite, g t ≠ 0 := by
  obtain ⟨a, ha⟩ := Module.Projective.exists_dual_ne_zero F hc
  filter_upwards [((map a hg).toRat.nz ha)] with t ht
  exact fun h => ht (by rw [h, map_zero])

theorem apply {A : F → M →ₗ[F] L} {g : F → M} (hA : Line c A) (hg : Line c g) :
    Line c (fun t => A t (g t)) := by
  induction hA with
  | const a => exact map a hg
  | add _ _ ih jk => exact ih.add jk
  | scale hs _ ih => exact scale hs ih
  | same _ eq ev ih =>
    exact ih.same (by rw [eq]) (ev.mono (fun t ht => by rw [ht]))

theorem mul {R : Type*} [Ring R] [Algebra F R] {g h : F → R}
    (hg : Line c g) (hh : Line c h) : Line c (fun t => g t * h t) :=
  (map (LinearMap.mul F R) hg).apply hh

theorem sum {I : Type*} [Fintype I] {A : I → F → M} (hA : ∀ i, Line c (A i)) :
    Line c (fun t => ∑ i, A i t) := by
  classical
  suffices ∀ s : Finset I, Line c (fun t => ∑ i ∈ s, A i t) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (const (c := c) (0 : M))
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hA a).add ih

end Line

/-- Lines of polynomial matrices are included among the vector-valued
rational expressions. -/
theorem lineMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (c : F) (A : Matrix n n F[X]) :
    Line c (fun t => (evalRingHom t).mapMatrix A) := by
  have entry (i j : n) : Line c (fun t => Matrix.single i j ((A i j).eval t)) :=
    Line.map (Matrix.singleLinearMap F i j) (Line.ofRat (RAt.poly (A i j)))
  have h := Line.sum (fun i => Line.sum (entry i))
  have eq : (fun t => (evalRingHom t).mapMatrix A) =
      fun t => ∑ i, ∑ j, Matrix.single i j ((A i j).eval t) := by
    funext t
    exact Matrix.matrix_eq_sum_single _
  rw [eq]
  exact h

theorem lineMatrixInverse {n : Type*} [Fintype n] [DecidableEq n]
    (c : F) (A : Matrix n n F[X]) (h : A.det.eval c ≠ 0) :
    Line c (fun t => ((evalRingHom t).mapMatrix A)⁻¹) := by
  have hA := lineMatrix c A.adjugate
  have hD := (RAt.poly A.det).inv h
  have eq (t : F) : ((evalRingHom t).mapMatrix A)⁻¹ =
       (A.det.eval t)⁻¹ • (evalRingHom t).mapMatrix A.adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, ← RingHom.map_det,
      RingHom.map_adjugate, coe_evalRingHom]
  simp_rw [eq]
  exact Line.scale hD hA

theorem lineInv [FiniteDimensional F M] {c : F} (A B : Module.End F M)
    (ok : IsUnit (A + c • B)) :
    (∀ᶠ t : F in cofinite, IsUnit (A + t • B)) ∧
      Line c (fun t : F => Ring.inverse (A + t • B)) := by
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
  have hv := (unitP c).mp ok
  have evt : ∀ᶠ t : F in cofinite, IsUnit (A + t • B) :=
    (RAt.polyNZ hv).mono fun t ht => (unitP t).mpr ht
  refine ⟨evt, ?_⟩
  have eq (t : F) (ht : IsUnit (A + t • B)) :
      E.symm.toLinearMap (((evalRingHom t).mapMatrix P)⁻¹) =
        Ring.inverse (A + t • B) := by
    rw [AlgEquiv.toLinearMap_apply, evalP]
    apply E.injective
    rw [AlgEquiv.apply_symm_apply]
    apply ((ht.map E).mul_right_inj).mp
    rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (ht.map E)),
        ← map_mul, Ring.mul_inverse_cancel _ ht, map_one]
  exact (Line.map E.symm.toLinearMap (lineMatrixInverse c P hv)).same
    (eq c ok) (evt.mono eq)

/-- Scalar extraction on a cofinite family is legitimate. -/
theorem lineZero [Infinite F] {c : F} {g : F → M}
    (hg : Line c g) (zero : ∀ᶠ t in cofinite, g t = 0) : g c = 0 := by
  by_contra hn
  obtain ⟨_, h0, h1⟩ := (zero.and (hg.nz hn)).exists
  exact h1 h0

end SymbolicRank

