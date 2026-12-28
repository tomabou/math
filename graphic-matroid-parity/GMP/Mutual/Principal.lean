import GMP.Mutual.Annihilator

/-!
# Restricting inverse pairings to original positions
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset
open Harmonic GMP.Local

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {C E : SignalSpace n m}

open Sum
open scoped Classical Matrix

open Face.Stair

variable {J K : h.Peak} {p : h.Loose} {g : h.Group}
  {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug}
  {A L X Y : SignalSpace n m} {d : ℕ}

namespace Bag

variable {h} (B : h.Bag)

open GMP.Refresh Matrix

theorem pairing_restrict (supp : ∀ x, X x ≠ 0 → x ∈ B.U) (C : SignalSpace n m) :
    Refresh.restrict B.U X ⬝ᵥ Refresh.restrict B.U C = X ⬝ᵥ C := by
  rw [dotProduct_comm,← dot_inject,dotProduct_comm]
  congr 1
  funext x
  by_cases inside : x ∈ B.U
  · simp [inject,Refresh.restrict,inside]
  simp [inject,inside,not_not.mp (mt (supp x) inside)]

theorem reciprocal_K (u v : ↥B.U → Bit) :
    u ⬝ᵥ B.K⁻¹ *ᵥ v = v ⬝ᵥ B.K⁻¹ *ᵥ u := by
  have sym : B.Kᵀ = B.K := Matrix.ext (fun i j => h.K0_symm _ _)
  rw [dotProduct_mulVec,← mulVec_transpose,transpose_nonsing_inv,sym,dotProduct_comm]

theorem restrict_reply (run : Change.Lineage G.matrix s t h.code)
    (r : B.Reply X C) (supp : ∀ x, X x ≠ 0 → x ∈ B.U) :
    B.K *ᵥ Refresh.restrict B.U C = Refresh.restrict B.U X := by
  funext i
  have major := B.U_major i.property
  let E := h.wave run major
  have w : Wave t h.K0 i.val E := h.waveform run major
  change (B.K *ᵥ fun j : ↥B.U => C j.val) i = X i.val
  rw [B.restriction r.here i w,Harmonic.symmetric,← B.reply_pair r (B.wave_here w),dotProduct,
    sum_eq_single_of_mem i.val (mem_univ _),w.unit,one_mul]
  intro x _ diff
  by_cases off : X x = 0
  · rw [off,mul_zero]
  apply mul_eq_zero_of_left
  by_contra ne
  exact h.major_dummy ((w.pure _ ne).resolve_left diff) (B.U_major (supp _ off))

theorem solved_K (run : Change.Lineage G.matrix s t h.code)
    (sol : B.Solves c₁ C) (valid : B.Unused c₁) :
    B.K⁻¹ *ᵥ B.vector c₁ = Refresh.restrict B.U C := by
  rw [← B.solve_K run valid sol,mulVec_mulVec,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr B.regular_K),one_mulVec]
  rfl

theorem solved_delta (run : Change.Lineage G.matrix s t h.code)
    (sol : B.Reply X C) (supp : ∀ x, X x ≠ 0 → x ∈ B.U) :
    B.K⁻¹ *ᵥ Refresh.restrict B.U X = Refresh.restrict B.U C := by
  rw [← B.restrict_reply run sol supp,mulVec_mulVec,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr B.regular_K),one_mulVec]

end Bag
end GMP.Panels.FrozenChart
