import Rank2.Resize.Algorithm
import Rank2.UniformGrid.Verified
import Rank2.UniformElim.Strassen

/-! A first fully uniform instantiation. Direct evaluation of the
three projective values is needed only at the reduced dimension. -/
set_option autoImplicit false
namespace Rank2.Resize
open UniformMM Polynomial RightBasis
open UniformPre (Reduced)
variable {n p m C : ℕ} {B : Config} {D E s : ℝ}

def gridCore (B : Config) : Core :=
  fun _ _ _ h _ a =>
    let z := UniformGrid.run B h a
    ⟨(z.val.1,z.val.2.get),z.work+4,z.peak⟩

def grid (B : Config) : Algorithm := applyCore B (gridCore B)

noncomputable def gridBill (D s : ℝ) (m : ℕ) :=
  D * 3^m * (extent (4*m) (4*m) m:ℝ)^s + 4

theorem grid_rated (h : UniformGrid.Solves B C D s) :
    Rated (gridCore B) true (gridBill D s) := by
  obtain ⟨P,hP⟩ := UniformGrid.polynomial C
  refine ⟨P.comp (X+X),fun d => ?_⟩
  let w := D*3^d * (extent (4*d) (4*d) d:ℝ)^s
  have hw : 0 ≤ w := by
    have hh := h.plain (0 : Reduced d ℚ)
    exact (Nat.cast_nonneg _).trans hh.2.2
  refine ⟨⌊w⌋₊+4,?_,?_,?_⟩
  · rw [Nat.cast_add,Nat.cast_ofNat]
    exact add_le_add (Nat.floor_le hw) le_rfl
  · intro K _ _ g a
    obtain ⟨b,hb⟩ := bounded g a
    obtain ⟨hr,hf,ht,_⟩ := h hb
    exact ⟨hr,Nat.add_le_add_right (Nat.le_floor ht) 4,
      fun _ => ⟨hf.optimal,hr.symm ▸ hf.optimal.witness,hf⟩⟩
  · intro x
    rw [eval_comp,eval_add,eval_X]
    have hd : d ≤ inputLength x := by
      by_cases hp : 0 < d
      · exact (dims_le x (by omega) (by omega)).2.2
      omega
    exact (h (input_small x)).2.2.2.trans ((hP _ _).trans
      (Precision.eval_le _ (Nat.add_le_add_right hd _)))

end Rank2.Resize

