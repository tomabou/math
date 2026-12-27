import WLMI.ThreadBits.Equipment

/-! # Two successive corrections at the dense return site -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace WLMI.ThreadBits
open History Height Height.Flow LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (Joint tree)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u J j k g D m i s d e : ℕ}
    {O : Origin K l r} {P : Policy}

def MirrorsGlass (C : Machine K) (T : Glass K n t) :=
  Twin.Program C.link
    (Twin.pair (Twin.vec (Fin n) (Twin.vec (Fin n) C.link)) (Shape.family C n))
    (Shape.family C n) T.program T.program

namespace GlassReady
variable {T : Glass K n t}

theorem undo (h : GlassReady C O j T) (eT : MirrorsGlass C T)
    (z : Flag.Both K n) (hz : O.dFrames z) (y : Memo n) :
    C.safe j (tree (Flag.undoCode T).program)
      (.prod ((Shape.dBoth C n).repr z) ((Shape.memo n).repr y)) := by
  let w := Flag.graft (z.2, y)
  have eg := Twin.Proofs.WLMI.Flag.graftCode C.link T T eT
  apply Runs.use _ _ (h.graft z.1 hz.1 w)
  apply Runs.pair
  · apply Runs.plain
    · rfl
    · erw [C.out_seq,C.out_fst,C.out_fst]; rfl
  · apply Runs.seq (y:=.prod ((Shape.dLife C n).repr z.2) ((Shape.memo n).repr y))
    · apply Runs.plain
      · rfl
      · erw [C.out_pair,C.out_seq,C.out_fst,C.out_snd,C.out_snd]; rfl
    · exact ⟨h.graft _ hz.2 y,C.repr (p:=Flag.graftCode T) eg (z.2,y)⟩

end GlassReady
end WLMI.ThreadBits
