import Rank2.Internal.Facing

/-! The two-point test and the exact fractional update. We multiply
out both denominators; no noncommutative division is implicit. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star
open Transfer Pencil
open Bridge (spike)
open scoped Matrix

variable {m : ℕ} {K : Type} [Field K] {i j k r : Fin m}
    {x ρ : Fin m → K} {p s t : K} {A S C : Mid m K}
    {M N D E : Mat2 K} {V : Set (Fin m)}

def Proper (M N : Mat2 K) : Prop := (Pure M ∧ Pure N) ∨ N = M.adjugate

theorem Proper.reverse (h : Proper M N) : Proper N M :=
  h.imp And.symm (by rintro rfl; exact (adj_adj _).symm)

theorem Proper.red (h : Proper M N) (hn : ¬Pure M) : N = M.adjugate :=
  h.resolve_left (fun hh => hn hh.1)

theorem Proper.blue (h : Proper M N) (hn : N ≠ M.adjugate) : Pure M ∧ Pure N :=
  h.resolve_right hn

theorem Proper.same (h : Proper M N) (hp : Pure M) : Pure N := by
  rcases h with hh|rfl
  · exact hh.2
  · exact hp.adj

theorem proper_of_affine (hs : Pure (M+N)) (hp : Pure (M*N)) : Proper M N := by
  by_cases hm : Pure M
  · exact Or.inl ⟨hm,by simpa using hs.sub hm⟩
  exact Or.inr (mirror_of_pure hs hp hm)

theorem tilt_mul (M N : Mat2 K) (x : K) :
    tilt x M * tilt x N = 1 + x • (M+N+x • (M*N)) := by
  rw [tilt,tilt,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.one_mul,Matrix.mul_add,
    Matrix.mul_one,Matrix.mul_smul,Matrix.smul_mul]
  module

theorem Aligned.endpoint (hr : Aligned A k r) (hi : Aligned A k i)
    (hs : Resolves A (scales (spike r t)) S) :
    Star.endpoint (advance A S) k i = gain A k i •
      (tilt (liftAmt A k r t) (face A k r i) * tilt (liftAmt A k r t) (face A k i r)) := by
  rw [Star.endpoint,hr.into hi.toLive hs,hr.outof hi.toLive hs,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (block A k i) (block A i k),hi.direct,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul]

theorem Solid.product (hm : Many K) (h : Solid A C ρ k V)
    (hr : r ∈ V) (hi : i ∈ V) (hl : Aligned A k r) (hg : Aligned A k i)
    (ht : t ≠ 0) (hv : Valid A C ρ r t) :
    Pure (face A k r i + face A k i r + liftAmt A k r t • (face A k r i * face A k i r)) := by
  have hs := of_regular hv.1
  have hx := h.shift (inside_spike hr t) (of_regular hv.2) hs
  have he := (hx.single hm hi).1
  rw [hl.endpoint hg hs,tilt_mul] at he
  have hy := (he.cancel hg.gain_ne).sub pure_one
  rw [add_sub_cancel_left] at hy
  exact hy.cancel (hl.pos hv.1 ht)

theorem Solid.pair (hm : Many K) (h : Solid A C ρ k V)
    (hr : r ∈ V) (hi : i ∈ V) (hl : Live A k r) (hg : Live A k i) :
    Proper (face A k r i) (face A k i r) := by
  obtain ⟨t,s,ht,hs,hne,hv,hw⟩ := hm.moves A C ρ r
  have h₁ := h.align hm hr hl
  have h₂ := h.align hm hi hg
  obtain ⟨he,hp⟩ := pure_affine (h.product hm hr hi h₁ h₂ ht hv)
    (h.product hm hr hi h₁ h₂ hs hw) (h₁.injective hv.1 hw.1 hne)
  exact proper_of_affine he hp

def Step (W Z : Cells m K) (r : Fin m) (x : K) (i j : Fin m) :=
  tilt x (W i r) * Z i j * tilt x (W r j) = W i j + x • (W i r * W r j)

theorem Live.unique (hi : Live A k i) (hj : Live A k j)
    (he : block A i k * M * block A k j = block A i k * N * block A k j) : M = N := by
  have ht := congrArg (fun X => (block A i k)⁻¹ * X * (block A k j)⁻¹) he
  simp only [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hi.d),
    Matrix.one_mul] at ht
  simpa only [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hj.e),
    Matrix.mul_one] using ht

theorem Aligned.new (hr : Aligned A k r) (hi : Live A k i) (hj : Live A k j)
    (hs : Resolves A (scales (spike r t)) S) :
    block (advance A S) i j =
      block A i k * (face A k i j + liftAmt A k r t • (face A k i r * face A k r j)) *
        block A k j := by
  rw [hr.slide hs,Matrix.mul_add,Matrix.add_mul,hi.body hj,← hi.body hr.toLive,
    ← hr.toLive.body hj,Matrix.mul_assoc _ (block A k r),← Matrix.mul_assoc (block A k r),
    ← Matrix.mul_assoc (block A k r),hr.direct,Matrix.smul_mul,Matrix.one_mul]
  simp only [Matrix.mul_assoc,Matrix.smul_mul,Matrix.mul_smul,smul_smul,liftAmt,
    mul_comm (gain A k r)]

theorem Aligned.step (hr : Aligned A k r) (hi : Live A k i) (hj : Live A k j)
    (hs : Resolves A (scales (spike r t)) S)
    (hi' : Live (advance A S) k i) (hj' : Live (advance A S) k j) :
    Step (face A k) (face (advance A S) k) r (liftAmt A k r t) i j := by
  have he := hi'.body hj'
  rw [hr.into hi hs,hr.outof hj hs,hr.new hi hj hs] at he
  apply hi.unique hj
  simpa only [Step,Matrix.mul_assoc] using he

theorem Aligned.in_unit (hr : Aligned A k r) (hi : Live A k i)
    (hs : Resolves A (scales (spike r t)) S) (hi' : Live (advance A S) k i) :
    IsUnit (tilt (liftAmt A k r t) (face A k i r)) := by
  have he := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hi'.d)
  rw [hr.into hi hs] at he
  exact isUnit_of_mul_isUnit_right he

theorem Aligned.out_unit (hr : Aligned A k r) (hi : Live A k i)
    (hs : Resolves A (scales (spike r t)) S) (hi' : Live (advance A S) k i) :
    IsUnit (tilt (liftAmt A k r t) (face A k r i)) := by
  have he := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hi'.e)
  rw [hr.outof hi hs] at he
  exact isUnit_of_mul_isUnit_left he

end Rank2.Internal.Star
