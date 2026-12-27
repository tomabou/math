import WLMI.SetupHeight.Letters
import WLMI.SetupHeight.Methods

/-! # Arbitrary subset masks, including all failing inputs -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
namespace WLMI.Setup
open History Twin BodyHeight WeightBits PivotBits.TraceCheck LV WLMI.Uniform WLMI.Flag
variable {r n k b : ℕ}

open Model Model.Build in
def gather {K : Type} [Field K] [DecidableEq K] :
    Build K (fun z : Input K r n × WLMI.Uniform.Coins r n => (readAll z.1,z.2))
      (1000*(r*n+1)) := by
  apply limit
  · exact Model.Build.pair (Half.combine ((Model.Build.atom .fst).proj₁.seq packCode)
      ((Model.Build.atom .fst).proj₂.proj₁.seq packCode)) (Model.Build.atom .snd)
  · ring_nf; omega

mirror_code WLMI.Setup.gather

open TallBits in
theorem masked_bound (l : ℕ) (z : Input ℚ r n) (a : WLMI.Uniform.Coins r n)
    (ha : Height.Table Height.rational (Matrix.of z.1) b)
    (hb : Height.Table Height.rational (Matrix.of z.2.1) b)
    (hk : b+b+(r*n+r*n)+1 ≤ k) :
    OK k (tree (randomCode (K:=ℚ) (r:=r) (n:=n) l).program)
      (.prod (inputValue z) ((mixLink r n).repr a)) := by
  obtain ⟨hx,hj,hn⟩ := mix_small ha hb a hk
  have hg : out (tree (gather (K:=ℚ) (r:=r) (n:=n)).program)
      (.prod (inputValue z) ((mixLink r n).repr a)) =
      (Twin.pair (vec (Fin (r*n+r*n)) eqQ) (mixLink r n)).repr (K:=ℚ) (readAll z,a) := by
    rw [← input_repr]
    exact build_out (I:=Twin.pair (inputLink ℚ r n) (mixLink r n))
      gather (Twin.Proofs.WLMI.Setup.gather eqQ) (z,a)

  have hm := build_out (I:=Twin.pair (vec (Fin (r*n+r*n)) eqQ) (mixLink r n))
    (J:=eqQ) mixCode (Twin.Proofs.WLMI.Uniform.mixCode eqQ) (readAll z,a)
  have hu := build_out (I:=eqQ) (J:=eqQ) nudgeCode
    (Twin.Proofs.WLMI.Uniform.nudgeCode eqQ) (mix (readAll z) a)
  apply PivotBits.TraceCheck.seq
  · exact PivotBits.TraceCheck.free rfl
  erw [hg]
  apply PivotBits.TraceCheck.seq
  · exact PivotBits.TraceCheck.free rfl
  erw [hm]
  apply PivotBits.TraceCheck.seq
  · simp only [eqQ,Twin.base,includeScalar_self]
    exact nudge_bound hx hj
  erw [hu]
  simp only [eqQ,Twin.base,includeScalar_self]
  exact basis_bound l hn

end WLMI.Setup
