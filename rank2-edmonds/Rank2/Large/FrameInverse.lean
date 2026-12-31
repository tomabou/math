import Rank2.Large.FrameRank

/-! The actual selected square minor can be stored with distinct row
and column index types. No dynamic choice of a bijection is needed. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Submodule Module Elim
variable {E I K : Type} [Field K] [Fintype E] [Fintype I]
  [DecidableEq E] [DecidableEq I] {r : ℕ} {A : Matrix E I K} {Q : Matrix I E K}

omit [DecidableEq I] in
theorem right_full (hp : Pivot A r Q) (hr : A.rank = Fintype.card E) :
    A * Q = 1 := by
  have he := hp.rank.symm.trans hr
  obtain ⟨f,j,h⟩ := hp
  have hf : Function.Bijective f := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨f.injective,by simpa using he⟩
  ext u v
  obtain ⟨x,rfl⟩ := hf.2 u
  obtain ⟨y,rfl⟩ := hf.2 v
  have hh := congrFun (congrFun h.onRows x) y
  rw [Matrix.submatrix_apply,Matrix.one_apply] at hh
  simp only [hh,Matrix.one_apply,f.injective.eq_iff]

omit [DecidableEq E] in
theorem left_full (hp : Pivot A r Q) (hr : A.rank = Fintype.card I) :
    Q * A = 1 := by
  have ht := right_full hp.transpose ((Matrix.rank_transpose _).trans hr)
  apply Matrix.transpose_injective
  rw [Matrix.transpose_mul,ht,Matrix.transpose_one]

namespace Residual.Live
variable {s b N : ℕ} {g : Gauge K} {P : Matrix E E K}
  {J : Finset E} {S D : Finset I} {T : Cache.Data E I K s}

omit [DecidableEq I] [Fintype I] in
theorem full (h : Live g N b A P J D S T) :
    (axes K J * pick A D).rank = J.card := by
  have hh : (pick A D).mulVecLin.range = space A D := (space_range A D).symm
  have hr := h.chart.seen.rank hh.le
  have he : (pick A D).rank = finrank K (space A D) := (space_rank A D).symm
  exact hr.trans (he.trans h.chart.dim)

omit [Fintype I] in
theorem inverse (h : Live g N b A P J D S T) {Q : Matrix D J K}
    (hp : Pivot (axes K J * pick A D) r Q) :
    axes K J * pick A D * Q = 1 ∧ Q * (axes K J * pick A D) = 1 := by
  have he := h.full
  exact ⟨right_full hp (he.trans (Fintype.card_coe J).symm),
    left_full hp ((he.trans h.count.symm).trans (Fintype.card_coe D).symm)⟩

omit [Fintype I] in
theorem formula (h : Live g N b A P J D S T) {Q : Matrix D J K}
    (hp : Pivot (axes K J * pick A D) r Q) :
    P = 1 - pick A D * Q * axes K J := by
  exact h.chart.rectangular (B := pick A D) (space_range A D).ge (h.inverse hp).1

end Residual.Live
end Rank2.Large
