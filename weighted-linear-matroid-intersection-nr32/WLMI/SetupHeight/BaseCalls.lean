import WLMI.SetupHeight.Gather

/-! # Separating the first two solver calls from the formation of their alphabets -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
namespace WLMI.Setup
open History Twin BodyHeight WeightBits PivotBits.TraceCheck LV WLMI.Uniform WLMI.Flag
open Skin.Final
variable {r n k j b l t u : ℕ} {z : Input ℚ r n} {F : Book r n l b t}

abbrev withLetters (r n l : ℕ) :=
  Twin.pair (vec (Fin l) TallBits.eqQ) (inputLink ℚ r n)

def BaseCall (k u : ℕ) (F : Book r n l b t) (s : Alphabet ℚ l) (z : Input ℚ r n) : Prop :=
  Limited k u F.call ((withLetters r n l).repr (s,z))

theorem radix_ready (a : Unit) (h : BaseCall k u F (radix ℚ l) z) :
    Limited k u (byRadix F) (.prod (inputValue z) ((same (A:=Unit)).repr a)) := by
  rw [← input_repr]
  apply limited_typed (I:=Twin.pair (inputLink ℚ r n) same) (J:=withLetters r n l)
    F.call (Model.Build.pair (radixCode l) (Model.Build.atom .fst))
    (Twin.Program.pair (Twin.Proofs.WLMI.Flag.radixCode TallBits.eqQ
      (Twin.pair (inputLink ℚ r n) same) l) (.atom .fst)) (z,a)
  · exact free rfl
  exact h

theorem mix_ready (a : WLMI.Uniform.Coins r n)
    (ha : Height.Table Height.rational (Matrix.of z.1) j)
    (hb : Height.Table Height.rational (Matrix.of z.2.1) j)
    (hk : j+j+(r*n+r*n)+1 ≤ k)
    (h : BaseCall k u F (randomWord l z a) z) :
    Limited k u (byMix F) (.prod (inputValue z) ((mixLink r n).repr a)) := by
  rw [← input_repr]
  apply limited_typed (I:=Twin.pair (inputLink ℚ r n) (mixLink r n)) (J:=withLetters r n l)
    F.call (Model.Build.pair (randomCode l) (Model.Build.atom .fst))
    (Twin.Program.pair (Twin.Proofs.WLMI.Uniform.randomCode TallBits.eqQ l) (.atom .fst)) (z,a)
  · apply PivotBits.TraceCheck.pair
    · have h₀ := masked_bound l z a ha hb hk
      rw [← input_repr] at h₀
      exact h₀
    exact free rfl
  exact h

end WLMI.Setup
