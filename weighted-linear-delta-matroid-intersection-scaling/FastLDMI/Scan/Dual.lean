import FastLDMI.Scan.Silent

/-!
# Testing against an entire output subspace by testing the columns
-/
open Matrix Finset
open scoped Matrix
namespace FastLDMI.Scan.State
open Star
variable {V K F : Type} [Fintype V] [DecidableEq V] [Field K] [Field F]
  {D : Data V K} {M : Model D} {s : State V K}
  {φ : K →+* F} {i j : V} {u v : V → F}

theorem Valid.sum_groups (h : s.Valid M) (v : V → F) :
    ∑ i ∈ s.groups, h.frame.cut i v = v := by
  ext j
  rw [Finset.sum_apply,sum_eq_single (s.tag j)]
  · exact if_pos (h.shape.fix j).symm
  · intro i hi ne
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    exact if_neg fun g => ne (g.trans (h.shape.fix k)).symm
  · intro bad; exact (bad (mem_image_of_mem _ (mem_univ _))).elim

theorem Valid.cut_in (h : s.Valid M) (n : 0 < s.stamp j) (e : s.tag j = s.tag i) :
    h.frame.cut i (lift φ (s.vector j)) = lift φ (s.vector j) := by
  ext k
  by_cases g : s.tag k = s.tag i
  · exact if_pos g
  · have a : j ≠ k := fun u => g (u ▸ e)
    have b : s.side j ≠ k := fun u => g (u ▸ (h.local_col n).trans e)
    rw [show h.frame.cut i (lift φ (s.vector j)) k = 0 from if_neg g]
    simp only [vector,lift,map_zero,col,Pi.sub_apply,Pi.smul_apply,delta,if_neg a,if_neg b,
      smul_zero,sub_zero]

theorem Valid.cut_out (h : s.Valid M) (n : 0 < s.stamp j) (e : s.tag j ≠ s.tag i) :
    h.frame.cut i (lift φ (s.vector j)) = 0 := by
  rw [← h.frame.cut_zero i]
  refine h.frame.cut_eq.mpr fun k g => ?_
  have a : j ≠ k := fun u => e ((congrArg s.tag u).trans g)
  have b : s.side j ≠ k := fun u => e ((h.local_col n).symm.trans ((congrArg s.tag u).trans g))
  simp only [vector,lift,map_zero,col,Pi.sub_apply,Pi.smul_apply,delta,if_neg a,if_neg b,
    smul_zero,sub_zero,Pi.zero_apply]

namespace Closed
variable (h : s.Closed M)
include h

theorem kills_cut (z : s.Silent φ u) (out : h.valid.frame.Out (lift φ (s.label D)) v)
    (i : V) : u ⬝ᵥ h.valid.frame.cut i v = 0 := by
  cases g : s.mode i with
  | off =>
    have y : h.valid.frame.cut i v = 0 := by
      rw [← h.valid.frame.cut_zero i]
      exact h.valid.frame.cut_eq.mpr fun _ e => out.off _ ((has_tag e).1.trans g)
    rw [y,dotProduct_zero]
  | pin =>
    refine sum_eq_zero fun j _ => ?_
    by_cases e : s.tag j = s.tag i
    · have p := (has_tag e).1.trans g
      rw [show h.valid.frame.cut i v j = v j from if_pos e]
      by_cases f : D.hub j = j
      · have q := h.silent_pin z p
        rw [f] at q
        rw [q,zero_mul]
      · rw [out.pin _ p f,mul_zero]
    · rw [show h.valid.frame.cut i v j = 0 from if_neg e,mul_zero]
  | full =>
    rw [← Frame.cut_dot,h.proportional z g,smul_dotProduct,Frame.cut_dot,
      out.full i g,smul_zero]

theorem kills (z : s.Silent φ u) (out : h.valid.frame.Out (lift φ (s.label D)) v) :
    u ⬝ᵥ v = 0 := by
  rw [← h.valid.sum_groups v,dotProduct_sum]
  exact sum_eq_zero fun i _ => h.kills_cut z out i

end Closed
end FastLDMI.Scan.State
