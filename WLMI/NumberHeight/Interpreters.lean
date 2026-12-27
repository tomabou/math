import WLMI.NumberHeight.Tags
import WLMI.ThreadBits.Implemented

/-! # Numerical representation on both solver interpreters -/
noncomputable section
set_option maxHeartbeats 100000
set_option maxRecDepth 8192
namespace WLMI.ThreadBits.Indexing
open History Height Design Design.Power Model
open Twin (Value Instruction tree Link)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
  {N P R a b d h i j k l m n r u t : ℕ}
  {x y : V} {p q z : Twin.Tree}
set_option linter.unusedSectionVars false

theorem clean_scalar (b : ℕ) (x : ℚ) :
    Clean b (nativeMachine.code x) := by
  change Clean _ ((Twin.base (@Eq ℚ)).repr x)
  simp only [Twin.base,Twin.includeScalar_self]
  intro _ h; cases h

theorem directNumbers : Numbers nativeMachine :=
  ⟨direct,nativeFitLaws,after_regular,clean_scalar⟩

open _root_.WLMI.Uniform GateBits
variable {d U : ℕ} {c : Uniform.Ticket d} {E : Type} [Field E] [Algebra ℚ E] [NeZero d]

theorem counted {R : Runtime K} (H : Checks R) (L : Laws H.machine)
    (hf : ∀ b (x : K), Clean b (H.machine.code x)) : Numbers H.machine :=
  ⟨L,H.fitLaws,(congrArg AfterFold (show H.machine.out = value R.gates R.U R.load from rfl)).mpr
    (after_mapped R.gates R.U R.load),hf⟩

theorem vector_clean (b : ℕ) (x : Fin d → ℚ) :
    Clean b ((GateBits.vector d).repr (K:=ℚ) x) := by
  change Clean b (.array fun i : Fin d => Twin.includeScalar ℚ ℚ (x i))
  simp only [Twin.includeScalar_self]
  exact Clean.array fun _ => by intro _ h; cases h

theorem coordinates (p : Generator ℚ E c) (Q : MM.Square) (A B : Tab ℚ r n)
    (hu : fits Q d U) : Numbers (GateBits.machine p Q A B hu) :=
  counted (checks p Q A B hu) (GateBits.laws p Q A B hu) (vector_clean (d:=d))

end WLMI.ThreadBits.Indexing
