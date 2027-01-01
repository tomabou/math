import FastLDMI.TS2.Border.Scalar
import FastLDMI.Ports.Pack

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Border

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {J : Finset V}
    {B Q : Matrix V V K} {f r z : V → K} {u : K}

variable {U : Type} [Fintype U] [DecidableEq U]
    {h b : U} {e : V → U} {M : Matrix U U K}

open Port

structure Duo (J : Finset V) (e : V → U) (h b : U) : Prop where
  injective : Set.InjOn e ↑J
  apart : h ≠ b
  first : ∀ i ∈ J, e i ≠ h
  second : ∀ i ∈ J, e i ≠ b

def split (e : V → U) (h b : U) : Bool ⊕ V → U
  | inl false => h
  | inl true => b
  | inr i => e i

theorem Duo.unique (a : Duo J e h b) :
    Set.InjOn (split e h b) ↑((univ : Finset Bool).disjSum J) := by
  rintro ((_ | _)|i) hi ((_ | _)|j) hj w
  · rfl
  · exact (a.apart w).elim
  · exact (a.first j (inr_mem_disjSum.mp hj) w.symm).elim
  · exact (a.apart w.symm).elim
  · rfl
  · exact (a.second j (inr_mem_disjSum.mp hj) w.symm).elim
  · exact (a.first i (inr_mem_disjSum.mp hi) w).elim
  · exact (a.second i (inr_mem_disjSum.mp hi) w).elim
  · exact congrArg Sum.inr (a.injective (inr_mem_disjSum.mp hi) (inr_mem_disjSum.mp hj) w)

theorem image_split (J : Finset V) (e : V → U) (h b : U) :
    (univ.disjSum J).image (split e h b) = J.image e ∪ {h,b} := by
  ext i
  simp [mem_image,Sum.exists,Bool.exists_bool,split,eq_comm,or_assoc,or_left_comm,or_comm]

theorem Duo.transport (a : Duo J e h b) (p : Alt M) (c : M h b = 0)
    (x : ∀ i ∈ J, M h (e i) = f i) (y : ∀ i ∈ J, M b (e i) = r i)
    (w : ∀ i ∈ J, ∀ j ∈ J, M (e i) (e j) = -B i j) :
    Reg M (J.image e ∪ {h,b}) ↔ KernelTest B J f r := by
  have n : ∀ i ∈ univ.disjSum J, ∀ j ∈ univ.disjSum J,
      probes B f r i j = M (split e h b i) (split e h b j) := by
    rintro ((_ | _)|i) hi ((_ | _)|j) hj
    · exact (p.diag _).symm
    · exact c.symm
    · exact (x j (inr_mem_disjSum.mp hj)).symm
    · exact (show M b h = 0 by rw [p.skew,c,neg_zero]).symm
    · exact (p.diag _).symm
    · exact (y j (inr_mem_disjSum.mp hj)).symm
    · exact (show M (e i) h = -f i by rw [p.skew,x _ (inr_mem_disjSum.mp hi)]).symm
    · exact (show M (e i) b = -r i by rw [p.skew,y _ (inr_mem_disjSum.mp hi)]).symm
    · exact (w i (inr_mem_disjSum.mp hi) j (inr_mem_disjSum.mp hj)).symm
  rw [← probes_reg,reg_fold n,image_split,and_iff_right a.unique]

end Border

end
end FastLDMI.TS2
