import WLMI.ThreadBits.SurveySelect

/-! # A rectangular column selector and its normalized red panel -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace WLMI.ThreadBits.Scanning
open History Height LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (tree Joint Value)
open PivotBits.TraceCheck (plain cat fork)
variable {K X : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n r l t a b c u J j k g D m i s d e h N L : ℕ}
  {O : Origin K l r} {x y : History.V}

variable {F : MM.Family a a a (a+a+d)} {Q : Copanel.Select K n r t} {T : Kit K n r u}

def redPrice (C : Machine K) (F : MM.Family a a a (a+a+d)) (r b : ℕ) :=
  max (Wide.queryFee C F r b) (Product.fee C F.rule (r+r) b)

theorem panel (ht : Wide.Returning C F T) (f : Fin n)
    (Y : Mat K r n) (v : Fin r → Fin (n+r)) (h : Table C.g Y b) :
    C.safe (redPrice C F r b) (tree (Copanel.panelBuild T f).program)
      (.prod (C.matrix Y) ((Wide.positions (n+r) r).repr v)) := by
  let j := redPrice C F r b
  let M := Normalize.minor (Skin.guide Y) v
  have hm : Table C.g M b := (Wide.guideTable h).select v
  have hi := (ht.one.invert M hm).mono (show Inverse.price C F (r+r) b ≤ j by
    unfold j redPrice Wide.queryFee; omega)
  apply C.pair (C.free rfl)
  apply Runs.use (.prod (C.matrix (M⁻¹ : Sq K r)) (C.matrix Y))
  · apply Runs.pair _ (Inverse.left C _ _)
    apply Runs.seq _ hi
    apply Runs.seq (y:=.prod (C.matrix (Skin.guide Y)) ((Wide.positions (n+r) r).repr v))
    · apply Runs.pair _ (Inverse.right C _ _)
      apply Runs.seq (y:=.prod (C.matrix (Skin.guide Y)) ((Shape.wt (n+r)).repr
        (Skin.zeros (fun _ => 0) r))) _ (Inverse.left C _ _)
      apply Runs.seq (y:=.prod (C.matrix Y) ((Shape.wt n).repr (fun _ => 0)))
      · apply Runs.plain; rfl; threadOut C
        congr 1
        exact C.repr (I:=Twin.pair (Inverse.matLink C r n) (Wide.positions (n+r) r))
          (J:=Shape.wt n) (p:=Build.table (f:=fun _ _ => (0:ℝ)) (Build.atom .zero))
          (.table _ (.atom .zero)) (Y,v)
      · exact ⟨C.free rfl,C.repr (p:=Skin.guideCode)
          (Twin.Proofs.WLMI.Skin.guideCode C.link) (Y,fun _ => 0)⟩
    · exact ⟨C.free rfl,C.repr (p:=Normalize.minorCode)
        (Twin.Proofs.WLMI.Normalize.minorCode C.link) (Skin.guide Y,v)⟩
  · exact C.mono (ht.back _ Y h) (le_max_right ..)


theorem redCode (ht : Wide.Returning C F T) (hq : Select C F Q)
    (A : Pack K n r) (h : Table C.g A.2.1 b) :
    C.safe (redPrice C F r b) (tree (Copanel.redCode Q T).program)
      ((Wide.pack C n r).repr A) := by
  let Y := A.2.1
  let v := Q.find (Skin.guide Y) (Skin.zeros (fun _ => 1) r)
  apply Runs.use (.prod (C.matrix Y) ((Wide.positions (n+r) r).repr v))
  · apply Runs.pair
    · apply Runs.plain; rfl; threadOut C
      rfl
    · apply Runs.seq (y:=(Picker.matrixWeight C (n+r) r).repr (K:=ℚ)
        (Skin.guide Y,Skin.zeros (fun _ => 1) r))
      · apply Runs.seq (y:=.prod (C.matrix Y) ((Shape.wt n).repr (fun _ => 1)))
        · apply Runs.plain; rfl; threadOut C
          refine congrArg (Value.prod (C.matrix Y)) ?_
          exact C.repr (I:=Wide.pack C n r) (J:=Shape.wt n)
            (p:=Build.table (f:=fun _ _ => (1:ℝ)) (Build.atom .one)) (.table _ (.atom .one)) A
        · exact ⟨C.free rfl,C.repr (p:=Skin.guideCode)
            (Twin.Proofs.WLMI.Skin.guideCode C.link) (Y,fun _ => 1)⟩
      · exact ⟨C.mono (hq.query _ _ (Wide.guideTable h)) (le_max_left ..),
          C.repr (p:=Q.code) hq.mirror.choose (Skin.guide Y,Skin.zeros (fun _ => 1) r)⟩
  · exact panel ht ⟨0,Q.pos⟩ _ _ h

end WLMI.ThreadBits.Scanning
