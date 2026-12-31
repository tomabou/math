import Rank2.Compiled
import Rank2.Complete.Support
import Rank2.Complete.Aspect

/-! An explicit corollary in the variable count with the rank,
monomial support and its interpretation over every extension field.
In particular it applies if the two dimensions are O(1+m). -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
namespace Rank2
open Complete UniformResult
variable {ε : ℝ}

/-- In recovery mode the support is first among the supports of
nonzero monomials of maximum minors, and of rank-attaining points
over every extension containing at least three values. -/
theorem compiled_width (hε : 0 < ε) :
    ∃ (r : Device.Image) (A : ℝ), 0 < A ∧
      (∀ full, Stable (r.program.run full) ∧ Complete.Binary (r.program.run full)) ∧
      ∀ (H : ℝ), 0 < H → ∀ (n p m : ℕ) (full : Bool),
        (extent n p m:ℝ) ≤ H * (width m:ℝ)^(if full then (14:ℝ)/9 else 599/450) →
      ∀ (K : Type) [Field K] [DecidableEq K] (a : Data n p m K) (g : K → ℕ),
        let t := r.program.run full K g a
        t.val.1 = Pencil.rank a (Support.all m) ∧
        (t.work:ℝ) ≤ A * (H^(9/4+ε/2)+1) *
          (width m:ℝ)^((if full then (7:ℝ)/2 else 599/200)+ε) ∧
        (full = true → Pencil.Solution a t.val.1 t.val.2) := by
  obtain ⟨r,A,_,_,hA,_,h⟩ := compiled (half_pos hε)
  refine ⟨r,2*A,by positivity,fun b => ⟨(h b).1,(h b).2.1⟩,?_⟩
  intro H hH n p m full hs K _ _ a g
  obtain ⟨_,hb⟩ := (h full).2.2.2
  obtain ⟨w,hw,ha,_⟩ := hb n p m
  obtain ⟨he,ht,hu⟩ := ha K a g
  refine ⟨he,?_,hu⟩
  rw [mul_assoc (2*A)]
  exact (Nat.cast_le.mpr ht).trans (hw.trans (mul_le_mul_of_nonneg_left
    (width_control (full:=full) hε hH hs) (by positivity)))

end Rank2
