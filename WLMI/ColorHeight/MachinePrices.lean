import WLMI.ColorHeight.MachineCheck
import WLMI.Blocking.ThinBegin

/-! # Nonlinear operands of the generated price readouts and corrections

Every hypothesis refers to an input array. The scale, the raw input
weights, the offset and the additive correction arrays can be arbitrary.
-/
noncomputable section
namespace WLMI.ThreadBits.Laws
open History BodyHeight Twin WeightBits
variable {k m q : ℕ} {x : V}
  {K : Type} [Field K] [DecidableEq K] {C : Machine K}

theorem rank_offset (L : Laws C)
    (h1 : Args (Priced k) x.fst) :
    C.safe k (tree (Flag.offsetCode (K:=K) (n:=q)).program) x := by
  apply L.checked (m:=(.pair .known .any)) _ _ rfl rfl
  exact ⟨h1,trivial⟩

theorem rank_polish (L : Laws C)
    (h1 : Args (Priced k) x.snd.fst) :
    C.safe k (tree (Flag.touchCode (K:=K) (n:=q)).program) x := by
  apply L.checked (m:=(.pair .any (.pair .known .any))) _ _ rfl rfl
  exact ⟨trivial,⟨h1,trivial⟩⟩

theorem rank_lift (L : Laws C)
    (h1 : Args (Priced k) x.fst.snd.fst)
    (h2 : Args (Priced k) x.snd.snd.snd.fst) :
    C.safe k (tree (Flag.fullZCode (K:=K) (n:=q) (m:=m)).program) x := by
  apply L.checked (m:=(.pair (.pair .any (.pair .known .any)) (.pair .any (.pair .any (.pair .known .any))))) _ _ rfl rfl
  exact ⟨⟨trivial,⟨h1,trivial⟩⟩,⟨trivial,⟨trivial,⟨h2,trivial⟩⟩⟩⟩

theorem rank_shade (L : Laws C)
    (h1 : Args (Priced k) x.snd.fst.snd.fst)
    (h2 : Args (Priced k) x.snd.snd.snd.snd.fst) :
    C.safe k (tree (Flag.shadeCode (K:=K) (n:=q) (m:=m)).program) x := by
  apply L.checked (m:=(.pair .any (.pair (.pair .any (.pair .known .any)) (.pair .any (.pair .any (.pair .known .any)))))) _ _ rfl rfl
  exact ⟨trivial,⟨⟨trivial,⟨h1,trivial⟩⟩,⟨trivial,⟨trivial,⟨h2,trivial⟩⟩⟩⟩⟩

theorem digit_output (L : Laws C)
    (h1 : Args (Priced k) x.snd.snd.snd.snd.fst.snd.fst.snd) :
    C.safe k (tree (Flag.finalCode (K:=K) (n:=q)).program) x := by
  apply L.checked (m:=(.pair .any (.pair .any (.pair .any (.pair .any (.pair (.pair .any (.pair (.pair .any .known) .any)) .any)))))) _ _ rfl rfl
  exact ⟨trivial,⟨trivial,⟨trivial,⟨trivial,⟨⟨trivial,⟨⟨trivial,h1⟩,trivial⟩⟩,trivial⟩⟩⟩⟩⟩

theorem header_output (L : Laws C)
    (h1 : Args (Priced k) x.snd.snd.snd.fst.snd) :
    C.safe k (tree (Copanel.outputCode (K:=K) (n:=q)).program) x := by
  apply L.checked (m:=(.pair .any (.pair .any (.pair .any (.pair (.pair .any .known) .any))))) _ _ rfl rfl
  exact ⟨trivial,⟨trivial,⟨trivial,⟨⟨trivial,h1⟩,trivial⟩⟩⟩⟩

end WLMI.ThreadBits.Laws
