import WLMI.ThreadBits.Switch
import WLMI.ThreadBits.ProposeDense
import WLMI.ThreadBits.Reports

/-! # Certificates for the three local routines in a short aspect ratio -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace WLMI.ThreadBits
open History Height Height.Flow LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (Joint tree)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u J j k g D m i s d e : ℕ}
    {O : Origin K l r} {P : Policy}

namespace Materialize
open Twin (world)

theorem restore (B : ∀ o : Twin.World, MM.Product o.El n n r u) (eB : coherent% B)
    {U : Glass K n a} (hb : PanelsReady C O j (B (world K))) (hu : GlassReady C O j U)
    (ho : Roots C O i) (hi : i ≤ j) (z : Split.Kept K n r l) (hz : O.wKept z) (y : Memo n) :
    JTrace C j (Jet.plain ((Split.expand (l:=l) (B (world K))).seq (graftCode U)))
      (.prod ((Shape.kept C n r l).repr z) ((Shape.memo n).repr y)) := by
  have es := Twin.Proofs.WLMI.Skin.Split.expand (l:=l) C.link (B (world K)) (B (world K))
    (eB (world K) (world K) C.link)
  apply JTrace.plain
  apply Runs.use _ _ (hu.graft (Skin.showCut z.2.1,z.2.2) (ProgramPath.switch hz.2) y)
  exact ⟨expansion hb ho hi z hz y,C.repr (p:=Split.expand (B (world K))) es (z,y)⟩

theorem ready (B : ∀ o : Twin.World, MM.Product o.El n n r u) (eB : coherent% B)
    (U : Glass K n a) (F : Families K n J)
    (hh : sizeOK P n J D g) (hk : k ≤ n)
    (hs : 100000*(n+1)^2 + 100*(P.error+P.margin) + u+a+
      (J+1)*planFee n J D ≤ t)
    (hb : PanelsReady C O j (B (world K))) (hu : GlassReady C O j U)
    (ho : Roots C O i) (hi : i ≤ j) (hn : n+n ≤ 2^i)
    (he : P.error ≤ j) (hm : P.margin ≤ j)
    (hf : FitsCode C j (F k hk)) (ha : PlansCode C j F D k) :
    Equipped C O j i (Split.tools (b:=b) (B (world K)) U F hh hk hs) := by
  refine ⟨?_,?_,restore B eB hb hu ho hi,?_,ranks_near _ U F hh hk hs hn,
    O.nearPlot _ U F hh hk hs,he,hm⟩
  · intro x hx
    apply JTrace.plain
    exact C.pair (C.free rfl) (C.seq (C.free rfl) (hf _))
  · intro x hx
    apply JTrace.carry
    apply JTrace.plain
    exact C.seq (C.free rfl) (ha _)
  · intro X
    rfl

end Materialize
end WLMI.ThreadBits
