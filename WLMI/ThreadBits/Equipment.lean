import WLMI.ThreadBits.Result

/-! # The local operations within one level of the two solvers -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace WLMI.ThreadBits
open History Height Height.Flow LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (Joint tree)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u J j k g D m i s d e : ℕ}
    {O : Origin K l r} {P : Policy}

open PivotBits.TraceCheck (plain)

structure Equipped (C : Machine K) (O : Origin K l r) (j i : ℕ)
    (T : Split.Tools K n r l P k J g t b) : Prop where
  initial : ∀ x, O.wRound x → JTrace C j T.initial ((Shape.wRound C n r l).repr x)
  plot : ∀ x, O.wNew x → JTrace C j T.plot ((Shape.wNew C n r l).repr x)
  kept : ∀ z, O.wKept z → ∀ d,
    JTrace C j T.sew (.prod ((Shape.kept C n r l).repr z) ((Shape.memo n).repr d))
  combine : ∀ X : Type, plain (tree (T.combine (X:=X)).program) = true
  ranked : Ranked i T.sew
  maps : O.wPlot T
  error : P.error ≤ j
  margin : P.margin ≤ j

structure GlassReady (C : Machine K) (O : Origin K l r) (j : ℕ)
    (T : Glass K n t) : Prop where
  graft : ∀ z : Flag.Life K n, O.dOut z.1 → ∀ y,
    C.safe j (tree (graftCode T).program)
      (.prod ((Shape.dLife C n).repr z) ((Shape.memo n).repr y))

theorem JTrace.follow {X Y Z : Type} {p : Jet K X Y} {x : V} {f : Y → Z}
    (A : Build K f a) (h : JTrace C j p x)
    (ha : ∀ y, C.safe j (tree A.program) y) :
    JTrace C j (p.applyB A) x := fun ξ => C.seq (h ξ) (ha _)

end WLMI.ThreadBits
