import WLMI.ThreadBits.Tower
import WLMI.ThreadBits.WideCombine
import WLMI.ThreadBits.TransferBounds

/-! # The local bounds for the compact factored solver -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
namespace WLMI.ThreadBits
open History Height Height.Flow LV WLMI.Gauss WLMI.Flag WLMI.Skin WLMI.Flag.Tiers
open Twin (Joint tree world)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u J j k g D m i s d e U W R : ℕ}
    {O : Origin K (samples J) r} {F : Sharp} {M : MM.Shapes} {S : MM.Square}

variable {B : Spine.Supply}

structure NearTerms (C : Machine K) (O : Origin K (samples J) r)
    (F : Sharp) (B : Spine.Supply) (M : MM.Shapes) (S : MM.Square) (j i : ℕ)
    : Prop extends DenseTerms C O F M S j i where
  one : i ≤ j
  panel : ∀ n, n ≤ i → Product.fee C F.rule n (heightAt C O i) ≤ j
  down : ∀ n, n ≤ i → Transfer.wideFee C (a:=1000) (d':=251) F O i n ≤ j
  longDigits : ∀ {n u} (h : Skin.Local.Size n r u J), n ≤ i → ∀ {d} (hd : d ≤ 6),
    SolvedWide C O j i ((Skin.Local.digit_large F B M S h hd).program (world K))

namespace NearTerms
variable (H : NearTerms C O F B M S j i) (h : Skin.Local.Size n r u J) (hn : n ≤ i)
include H hn

theorem initial (hs : 0 < s) (he : s ≤ n) :
    Materialize.PanelsReady C O j (Skin.Local.product F hs h.pos (he.trans h.width)
      (h.big.trans h.width)) :=
  Materialize.panels F hs h.pos _ _ H.roots (H.panel s (he.trans hn))

theorem compactDigits (hs : 0 < s) (he : s ≤ n) (hd : d ≤ 6) :
    SolvedWide C O j i ((Skin.Local.digit_any F B M S h hs he hd).program (world K)) := by
  dsimp only [Skin.Local.digit_any]
  split
  · dsimp only [Skin.Local.digit_short,Split.CallBound.weaken]
    apply Materialize.borrow _ _ _ (H.initial h hn hs he) H.roots H.one
    exact H.digits hs (he.trans hn) (by have := h.log; omega) hd
  · dsimp only [Split.CallBound.weaken]
    exact H.longDigits _ (he.trans hn) hd

theorem child :
    SolvedWide C O j i ((Skin.Local.child F B M S h).program (world K)) := by
  dsimp only [Skin.Local.child,Split.CallBound.weaken]
  let s := startSize n (Skin.Local.cut n u) J
  have hs : s ≤ n := min_le_left ..
  apply Materialize.borrow _ _ _ (H.initial h hn (Skin.Local.limit h).1 hs) H.roots H.one
  apply H.toDenseTerms.paired
  exact hs.trans hn

end NearTerms
end WLMI.ThreadBits
