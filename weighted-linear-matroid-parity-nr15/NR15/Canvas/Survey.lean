import NR15.Canvas.Piles
import NR53.RobinSplitDepth
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Canvas

open NR53 NR53.Postorder NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Postorder.Split.Pages.Compressed NR53.Phys NR53.Phys.Bands Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {w : Nested.Grove} {i j k n h t r l d c D m : ℕ} {s : ℝ}
  {x : Postorder.Job F} {lit : Mem Bool} {U : List (Fin x.width)}

theorem open_input (u : ValidInput lit x U) : OpenInput lit x U := by
  refine ⟨?_,u.compact,u.padded⟩
  obtain ⟨b,α,π,q,P,B,A,W,t,r⟩ := u.licensed
  refine ⟨π,NR53.Wedge.Spin.forestForm A B,⟨⟨α.zone,?_⟩,t.readable,t.unique,
    fun e => t.line e,fun e => t.point e⟩,?_,r⟩
  · simpa only [zero_add,← t.length] using t.tape.taped.span
  · intro i hi e
    exact t.tape.same_rate (Nat.zero_le i) (by rw [zero_add,← t.length]; exact hi) e

def bill (n h l : ℕ) : ℝ :=
  200 * (n:ℝ) * h * (h+l:ℝ) * ((logFactor n:ℝ)+1)

theorem bill_mono {n' h' l' : ℕ} (a : n ≤ n') (b : h ≤ h') (c : l ≤ l') :
    bill n h l ≤ bill n' h' l' := by
  have := logFactor_mono a
  unfold bill; gcongr


end NR15.Canvas
