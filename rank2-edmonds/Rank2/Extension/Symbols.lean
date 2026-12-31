import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Discriminant
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Rank2.Extension.Eigen

/-! A list of d simultaneously diagonalizable matrices. Each splitting
coordinate sees d distinct values. The entries are indices in the small
prime field and polynomially many individual reads suffice. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Extension
open Matrix Algebra

variable {I F K L : Type} [Fintype I] [DecidableEq I] [Field F] [Field K] [Field L]
    {p d h : ℕ} [Fact p.Prime]

def Ground (s : Spectrum I K L) (f : K →+* L) : Prop :=
  ∀ (x : K) (i : I), s.See i (Matrix.scalar I x) (f x)

section Basis

variable [Algebra (ZMod p) F] [Algebra (ZMod p) L] [Module.Finite (ZMod p) F]
  [Algebra.IsSeparable (ZMod p) F] [IsAlgClosed L]
  (b : Module.Basis I (ZMod p) F) (e : I ≃ (F →ₐ[ZMod p] L))

def coefficients (x : F) : Sq I ℕ :=
  Matrix.of fun i j => (b.repr (b i * x) j).val

def rebase (M : Sq I ℕ) (K : Type) [Field K] : Sq I K := M.map (Nat.cast : ℕ → K)

omit [Fintype I] [DecidableEq I] [Module.Finite (ZMod p) F] [Algebra.IsSeparable (ZMod p) F] in
theorem coefficients_lt (x : F) (i j : I) : coefficients b x i j < p :=
  ZMod.val_lt _

theorem nonsingular : IsUnit (embeddingsMatrixReindex (ZMod p) L b e).det := by
  rw [isUnit_iff_ne_zero]
  intro he
  have hd := discr_eq_det_embeddingsMatrixReindex_pow_two (ZMod p) L b e
  rw [he, zero_pow (by decide : 2 ≠ 0)] at hd
  exact discr_not_zero_of_basis (ZMod p) b
    ((algebraMap (ZMod p) L).injective (hd.trans (map_zero _).symm))

omit [Module.Finite (ZMod p) F] [Algebra.IsSeparable (ZMod p) F] [IsAlgClosed L] in
theorem represents (f : K →+* L) (x : F) :
    f.mapMatrix (rebase (coefficients b x) K) * embeddingsMatrixReindex (ZMod p) L b e =
      embeddingsMatrixReindex (ZMod p) L b e * diagonal (fun i => e i x) := by
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_diagonal]
  have hh := congrArg (e j) (b.sum_repr (b i * x))
  rw [map_sum,map_mul (e j)] at hh
  refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) hh
  change f (((b.repr (b i * x) t).val : K)) * e j (b t) =
    e j ((b.repr (b i * x) t) • b t)
  rw [map_natCast,Algebra.smul_def,map_mul (e j),AlgHom.commutes]
  have hx (z : ZMod p) : (z.val : L) = algebraMap (ZMod p) L z := by
    rw [← map_natCast (algebraMap (ZMod p) L), ZMod.natCast_zmod_val]
  rw [hx]

end Basis

def SymbolTable (p d h : ℕ) (T : Fin d → Sq (Fin h) ℕ) :=
  (∀ a i j, T a i j < p) ∧
  ∀ (K L : Type) [Field K] [Field L] [CharP K p] [IsAlgClosed L] (f : K →+* L),
    ∃ (s : Spectrum (Fin h) K L) (z : Fin h → Fin d → L),
      Ground s f ∧ (∀ i, Function.Injective (z i)) ∧
      ∀ i a, s.See i (rebase (T a) K) (z i a)

theorem symbols (hh : h ≠ 0) (hd : d ≤ p^h) :
    ∃ T, SymbolTable p d h T := by
  let F := GaloisField p h
  let _ : Fintype F := Fintype.ofFinite _
  have hn := GaloisField.finrank p hh
  let b := Module.finBasisOfFinrankEq (ZMod p) F hn
  have hc : Fintype.card (Fin d) ≤ Fintype.card F := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card]
    exact hd.trans_eq (GaloisField.card p h hh).symm
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨fun a => coefficients b (u a),fun a i j => coefficients_lt _ _ _ _,?_⟩
  intro K L _ _ _ _ f
  let g := f.comp (ZMod.castHom (dvd_refl p) K)
  let _ : Algebra (ZMod p) L := g.toAlgebra
  let e := (Fintype.equivFinOfCardEq
    ((AlgHom.card (ZMod p) F L).trans hn)).symm
  let U := embeddingsMatrixReindex (ZMod p) L b e
  have hU : IsUnit U.det := nonsingular b e
  refine ⟨splitting f U hU,fun i a => e i (u a),
    split_ground f U hU,fun i => (e i).injective.comp u.injective,?_⟩
  intro i a
  exact split_see f U hU (represents b e f (u a)) i

end Rank2.Extension
