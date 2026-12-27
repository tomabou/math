import WLMI.Height.DropWide
import WLMI.Height.TotalStart

/-! # Retained tables in the typed recursive programs, on arbitrary tapes -/
noncomputable section
namespace WLMI.Height.Local
open Matrix Function WLMI.Gauss WLMI.Flag WLMI.Skin WLMI.Model WLMI.Model.Build WLMI.LV
variable {K X Y Z : Type} [Field K] [DecidableEq K] {l n m r t q e u : ℕ}

private theorem deliver {f : (X × Y) × Vec (Word l) m → Z}
    (p : Jet K X Y) (A : Build K f t) (x : X) (P : Z → Prop)
    (h : ∀ y w, P (f ((x,y),w))) (v : (p.carry.link (randomize A)).Space) :
    P ((p.carry.link (randomize A)).run x v).1 := by
  have he : ((p.carry.link (randomize A)).run x v).1 = f ((x,(p.run x v.1).1),v.2) :=
    (A.spec ((x,(p.run x v.1).1),v.2)).1
  exact he.symm ▸ h _ _

private theorem fallback {f : X × Option Y → Z}
    (p : Jet K X (Option Y)) (A : Build K f t) (x : X) (P : Z → Prop)
    (h : P (f (x,none))) (hs : Test.Safe p x (fun y => P (f (x,some y))))
    (v : (p.carry.applyB A).Space) : P ((p.carry.applyB A).run x v).1 := by
  have he : ((p.carry.applyB A).run x v).1 = f (x,(p.run x v).1) :=
    (A.spec (x,(p.run x v).1)).1
  rw [he]
  cases hv : (p.run x v).1 with
  | none => exact h
  | some y => exact hs v y hv

variable {g : Gauge K} {j B : ℕ}

theorem denseCallSafe (T : Glass K (n+m) t) (p : Flag.Call K n l) (q e : ℕ)
    {z : Flag.Message K (n+m) l} (h : DenseOK g j B z.2.1) (hs : Letters g (letter z.1) j)
    (v : (denseCall T p q e).Space) :
    DenseOK g j B ((denseCall T p q e).run z v).1.1 :=
  deliver ((randomize (Flag.offerCode T)).link p) (dReplyCode T q e) z
    (fun y => DenseOK g j B y.1) (dReplySafe q e h hs) v

theorem wideCallSafe (T : Kit K (n+m) r t) (i : Fin (n+m)) (U : Lookup K n m u)
    (p : Skin.Call K n r l) (q e : ℕ)
    {z : Skin.Message K (n+m) r l} (h : PackOK g j B z.2.1)
    (hs : Letters g (letter z.1) j) (hl : Selects T.lens)
    (v : (wideCall T i U p q e).Space) :
    PackOK g j B ((wideCall T i U p q e).run z v).1.1 :=
  fallback (Test.roundW T i U (pass p) q e) savedCode z
    (fun y => PackOK g j B y.1) h (Test.safe_roundW T i U (pass p) q e hl h hs) v

end WLMI.Height.Local
end
