import WLMI.BodyHeight.Checker
import WLMI.Blocking.ThinBegin

/-! # Nonlinear operands of the generated price readouts and corrections

Every hypothesis refers to an input array. The scale, the raw input
weights, the offset and the additive correction arrays can be arbitrary.
-/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits
variable {w : Fin n → ℚ} {u d m q : ℕ} {L : List Event} {x : V}
  {K : Type} [Field K] [DecidableEq K]

theorem rank_offset (hs : Segment w u d L)
    (h1 : Args (Level w u L d) x.fst) :
    Segment w u d (L ++ ev (tree (Flag.offsetCode (K:=K) (n:=q)).program) x) := by
  apply Mark.segment (m:=(.pair .known .any)) _ _ hs
  · rfl
  · exact ⟨h1,trivial⟩

theorem rank_polish (hs : Segment w u d L)
    (h1 : Args (Level w u L d) x.snd.fst) :
    Segment w u d (L ++ ev (tree (Flag.touchCode (K:=K) (n:=q)).program) x) := by
  apply Mark.segment (m:=(.pair .any (.pair .known .any))) _ _ hs
  · rfl
  · exact ⟨trivial,⟨h1,trivial⟩⟩

theorem rank_lift (hs : Segment w u d L)
    (h1 : Args (Level w u L d) x.fst.snd.fst)
    (h2 : Args (Level w u L d) x.snd.snd.snd.fst) :
    Segment w u d (L ++ ev (tree (Flag.fullZCode (K:=K) (n:=q) (m:=m)).program) x) := by
  apply Mark.segment (m:=(.pair (.pair .any (.pair .known .any)) (.pair .any (.pair .any (.pair .known .any))))) _ _ hs
  · rfl
  · exact ⟨⟨trivial,⟨h1,trivial⟩⟩,⟨trivial,⟨trivial,⟨h2,trivial⟩⟩⟩⟩

theorem rank_shade (hs : Segment w u d L)
    (h1 : Args (Level w u L d) x.snd.fst.snd.fst)
    (h2 : Args (Level w u L d) x.snd.snd.snd.snd.fst) :
    Segment w u d (L ++ ev (tree (Flag.shadeCode (K:=K) (n:=q) (m:=m)).program) x) := by
  apply Mark.segment (m:=(.pair .any (.pair (.pair .any (.pair .known .any)) (.pair .any (.pair .any (.pair .known .any)))))) _ _ hs
  · rfl
  · exact ⟨trivial,⟨⟨trivial,⟨h1,trivial⟩⟩,⟨trivial,⟨trivial,⟨h2,trivial⟩⟩⟩⟩⟩

theorem digit_output (hs : Segment w u d L)
    (h1 : Args (Level w u L d) x.snd.snd.snd.snd.fst.snd.fst.snd) :
    Segment w u d (L ++ ev (tree (Flag.finalCode (K:=K) (n:=q)).program) x) := by
  apply Mark.segment (m:=(.pair .any (.pair .any (.pair .any (.pair .any (.pair (.pair .any (.pair (.pair .any .known) .any)) .any)))))) _ _ hs
  · rfl
  · exact ⟨trivial,⟨trivial,⟨trivial,⟨trivial,⟨⟨trivial,⟨⟨trivial,h1⟩,trivial⟩⟩,trivial⟩⟩⟩⟩⟩

theorem header_output (hs : Segment w u d L)
    (h1 : Args (Level w u L d) x.snd.snd.snd.fst.snd) :
    Segment w u d (L ++ ev (tree (Copanel.outputCode (K:=K) (n:=q)).program) x) := by
  apply Mark.segment (m:=(.pair .any (.pair .any (.pair .any (.pair (.pair .any .known) .any))))) _ _ hs
  · rfl
  · exact ⟨trivial,⟨trivial,⟨trivial,⟨⟨trivial,h1⟩,trivial⟩⟩⟩⟩

end WLMI.BodyHeight
