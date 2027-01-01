import WLMI.ThreadBits.UndoDense

/-! # Registering dense return frames with bounded powers of two -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace WLMI.ThreadBits
open History Height Height.Flow LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (Joint tree)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u J j k g D m i s d e : ℕ}
    {O : Origin K l r} {P : Policy}

namespace GlassReady
variable {T : Glass K n t}

theorem record (L : Laws C) (hp : P.error ≤ j) (hq : P.margin ≤ j) (x : V) :
    C.safe j (tree (Flag.recordForCode (n:=n) (l:=l) (K:=K) P).program) x :=
  C.seq (C.free rfl) (L.life _ _ hp hq)

theorem again (L : Laws C) (hp : P.error ≤ j) (hq : P.margin ≤ j) (x : V) :
    C.safe j (tree (Flag.againCode (n:=n) (l:=l) (K:=K) P t).program) x := by
  apply C.seq (C.free rfl)
  apply C.seq _ (C.free rfl)
  apply C.pair (C.free rfl)
  exact C.pair (C.seq (C.free rfl) (record L hp hq _)) (C.seq (C.free rfl) (record L hp hq _))

theorem last (h : GlassReady C O j T) (L : Laws C) (hp : P.error ≤ j) (hq : P.margin ≤ j)
    (x : Flag.Pending K n l) (hx : O.dNew x.1) (y : Memo n) :
    C.safe j (tree (Flag.lastCodeD (l:=l) P T).program)
      (.prod ((Shape.dPending C n l).repr x) ((Shape.memo n).repr y)) := by
  let z := Flag.recordFor P x.1 x.1.2.2
  let u := Flag.renewD x.1.2.2.2.1 x.2.2.1 y
  have er := Twin.Proofs.WLMI.Flag.recordForCode (n:=n) (l:=l) C.link P
  have ec := Twin.Proofs.WLMI.Flag.combineCode (n:=n) C.link (Shape.colors n)
  apply C.seq _ (C.free rfl)
  apply Runs.use _ _ (h.graft z hx.2 u)
  apply Runs.pair
  · apply Runs.seq _ (show Runs C j _ _ _ from
      ⟨record L hp hq _,C.repr (p:=Flag.recordForCode P) er (x.1,x.1.2.2)⟩)
    apply Runs.plain
    · rfl
    · threadOut C; rfl
  · apply Runs.seq _ (show Runs C j _ _ _ from
      ⟨C.free rfl,C.repr (p:=Flag.combineCode) ec (x.1.2.2.2.1,x.2.2.1,y)⟩)
    apply Runs.plain
    · rfl
    · threadOut C; rfl

end GlassReady
end WLMI.ThreadBits
