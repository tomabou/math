import WLMI.SetupHeight.ThreadMachine
import WLMI.Trials.Single

/-! # The common interface to a weighted candidate, before the external verifier -/
noncomputable section
namespace WLMI.ThreadBits
variable {K : Type} [Field K] [DecidableEq K] {r n l b t : ℕ}

abbrev Machine.withLetters (C : Machine K) (r n l : ℕ) :=
  Twin.pair (Twin.vec (Fin l) C.link) (Uniform.inRel r n C.link)

def Call (C : Machine K) (k u : ℕ) (F : Uniform.Book r n l b t) (s : Flag.Alphabet K l)
    (z : Input K r n) : Prop :=
  ∀ ξ : (Twin.draw (F.call (K:=K)).tape).Space,
    C.safe k (.alarm u (Twin.tree (F.call (K:=K)).body))
      (.prod ((C.withLetters r n l).repr (s,z)) ((Twin.draw (F.call (K:=K)).tape).load ξ))

end WLMI.ThreadBits
end
