import FastLDMI.Window.Back

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan Polar Bundle Arbor Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] {h i j k : V} {B : Matrix V V K}
  {L M : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K} {θ : ℤ} {x y : Store V K} {d : Decision V K}
  {u : ℤ} {f g : V → K} {t : Finset V} {z : Trace (H V)}

namespace Arrival
variable (w : Arrival x t)
include w

theorem outer (n : x.m i ≠ x.m j) :
    tight x.q (reload x) i j = ((up x)ᵀ * tight x.q x.B * up x) i j := by
  obtain ⟨_,_,_,_,p⟩ := w.pending
  have y : tight x.q ((undo x).transformed x.B) = (up x)ᵀ * tight x.q x.B * up x := by
    rw [Decision.transformed,tight,(p.allowed.transpose.mul p.price).lead_mul p.allowed,
      p.allowed.transpose.lead_mul p.price,lead_transpose]; rfl
  rw [← y,tight_apply,tight_apply,reload,of_apply,if_neg n]

theorem shift (n : x.m i ≠ x.m j) :
    tight x.q (reload x) i j =
      tight x.q x.B i j + shear x i * tight x.q x.B (x.m i) j +
        tight x.q (reload x) i (x.m j) * shear x j := by
  have c : x.m i ≠ x.m (x.m j) := by rw [w.base.fix]; exact n
  rw [w.outer n,w.outer c,multiply_up,up_multiply,multiply_up,shear_fixed (w.base.fix j),
    mul_zero,add_zero]

theorem apart (n : (display x t).hub (inl i) ≠ (display x t).hub (inl j)) : x.m i ≠ x.m j := by
  intro v
  by_cases a : i ∈ t
  · exact n (by rw [show j = i from w.base.alone.only _ a _ (v.symm.trans (w.base.alone.fix _ a))])
  by_cases b : j ∈ t
  · exact n (by rw [show i = j from w.base.alone.only _ b _ (v.trans (w.base.alone.fix _ b))])
  exact n (by simp [display,problem,Motion.head,a,b,v])

theorem factor (i j : H V) (n : (display x t).hub i ≠ (display x t).hub j) :
    let E := display x t
    let D := display (release x) t
    D.B i j = E.B i j + drift x i * E.B (E.hub i) j + D.B i (E.hub j) * drift x j := by
  dsimp only
  rcases i with i|i <;> rcases j with j|j
  · have q := w.shift (w.apart n)
    have g (k) (m : k ∈ t) : shear x k = 0 := shear_fixed (w.base.alone.fix _ m)
    by_cases a : i ∈ t <;> by_cases b : j ∈ t <;>
      simpa [display,problem,Motion.head,a,b,drift,Motion.extend,release,
        show i ∈ t → shear x i = 0 from g i, show j ∈ t → shear x j = 0 from g j] using q
  all_goals simp [display,problem,Motion.head,drift,Motion.extend] <;> split <;> simp

end Arrival

end
end FastLDMI.Gliding
