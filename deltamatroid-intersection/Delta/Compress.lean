module

public import Delta.KernelAlgebra
public import Delta.Choice

/-! Compression preserves all comparisons of orders, including infinity.
No order or subtraction of orders is used in the fraction field. -/
@[expose] public section

namespace Delta
open Polynomial Matrix Sum Function Mode
noncomputable section
variable {F I J E : Type*} [Field F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

namespace BasisFor
variable {G : Matrix I (I ⊕ J) F[X]} {K : Matrix (I ⊕ J) J F[X]}

/-- Extend the basis on the left by any right inverse, only in the proof. -/
theorem scale (h : BasisFor G K) :
    ∃ d : RatF F, d ≠ 0 ∧ ∀ H : Matrix J (I ⊕ J) F[X],
      inc F (fromRows G H).det * d = inc F (H*K).det := by
  obtain ⟨L,hl⟩ := mulVec_surjective_iff_exists_right_inverse.mp h.onto
  let W := fromCols L (over K)
  have hi : Injective W.mulVec := by
    intro x y he
    rw [show W = fromCols L (over K) by rfl, fromCols_mulVec, fromCols_mulVec] at he
    have hh := congrArg (over G).mulVec he
    rw [mulVec_add,mulVec_add,h.ann,h.ann,add_zero,add_zero,
      mulVec_mulVec,mulVec_mulVec,hl,one_mulVec,one_mulVec] at hh
    rw [hh] at he
    have hr := h.inj (add_left_cancel he)
    exact (elim_sides x).symm.trans ((elim_eq.mpr ⟨hh,hr⟩).trans (elim_sides y))
  refine ⟨W.det,isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det W).mp
    (mulVec_injective_iff_isUnit.mp hi)),fun H => ?_⟩
  have hz : over G * over K = 0 := by rw [← over_mul,h.zero,over_zero]
  rw [← over_det, ← det_mul, over_rows, show W = fromCols L (over K) by rfl,
      fromRows_mul_fromCols,hl,hz,det_fromBlocks_zero₁₂,det_one,one_mul,
      ← over_mul, over_det]

theorem preserve (h : BasisFor G K) (H : Matrix J (I ⊕ J) F[X]) :
    (fromRows G H).det ≠ 0 ↔ (H*K).det ≠ 0 := by
  obtain ⟨d,hd,g⟩ := h.scale
  rw [← inc_ne, ← inc_ne (x := (H*K).det), ← g H, mul_ne_zero_iff, and_iff_left hd]

theorem cross_mul (h : BasisFor G K) (A B : Matrix J (I ⊕ J) F[X]) :
    (fromRows G A).det * (B*K).det = (A*K).det * (fromRows G B).det := by
  obtain ⟨d,_,hd⟩ := h.scale
  apply IsFractionRing.injective F[X] (RatF F)
  rw [map_mul,map_mul,← hd A,← hd B]
  ring

theorem compare (h : BasisFor G K) {H : Matrix J (I ⊕ J) F[X]} (hn : (fromRows G H).det ≠ 0)
    (A B : Matrix J (I ⊕ J) F[X]) :
    ord (fromRows G A).det ≤ ord (fromRows G B).det ↔ ord (A*K).det ≤ ord (B*K).det := by
  have hn' := (h.preserve H).mp hn
  rw [← ENat.add_le_add_iff_right (ord_ne_top.mpr hn'), ← trailingDegree_mul, ← trailingDegree_mul,
      h.cross_mul A H, h.cross_mul B H, trailingDegree_mul, trailingDegree_mul,
      ENat.add_le_add_iff_right (ord_ne_top.mpr hn)]

end BasisFor

variable [Fintype E] [DecidableEq E]

def orderOf (A B : Matrix (Pair E) (Pair E) F[X]) (σ : E → Mode) :=
  ord (pick A B σ).det

def Ready (A B : Matrix (Pair E) (Pair E) F[X]) :=
  (pick A B star).det ≠ 0 ∧ StepOK (orderOf A B)

def stacked (G : Matrix I (I ⊕ Pair E) F[X])
    (A B : Matrix (Pair E) (I ⊕ Pair E) F[X]) (σ : E → Mode) :=
  fromRows G (pick A B σ)

def linked (G : Matrix I (I ⊕ Pair E) F[X])
    (A B : Matrix (Pair E) (I ⊕ Pair E) F[X]) (σ : E → Mode) :=
  ord (stacked G A B σ).det

variable {G : Matrix I (I ⊕ Pair E) F[X]} {K : Matrix (I ⊕ Pair E) (Pair E) F[X]}
    {A B : Matrix (Pair E) (I ⊕ Pair E) F[X]}

theorem BasisFor.ne (h : BasisFor G K) (A B : Matrix (Pair E) (I ⊕ Pair E) F[X])
    (σ : E → Mode) :
    (stacked G A B σ).det ≠ 0 ↔ (pick (A*K) (B*K) σ).det ≠ 0 := by
  rw [← pick_mul]; exact h.preserve _

theorem BasisFor.link (h : BasisFor G K) (hn : (stacked G A B star).det ≠ 0)
    (σ τ : E → Mode) :
    linked G A B σ ≤ linked G A B τ ↔ orderOf (A*K) (B*K) σ ≤ orderOf (A*K) (B*K) τ := by
  rw [orderOf,orderOf,← pick_mul, ← pick_mul]
  exact h.compare hn _ _

theorem BasisFor.child (h : BasisFor G K) (hn : (stacked G A B star).det ≠ 0)
    (hs : StepOK (linked G A B)) : Ready (A*K) (B*K) := by
  refine ⟨(h.ne _ _ _).mp hn, fun σ i he => ?_⟩
  rw [min_le_iff, ← h.link hn, ← h.link hn, ← min_le_iff]
  exact hs σ i he

end
end Delta
