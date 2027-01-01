import WLMI.ThreadBits.Origin
import WLMI.ThreadBits.ReplyWide
import WLMI.ThreadBits.SendWide
import WLMI.ThreadBits.Equipment
import WLMI.ThreadBits.UndoDense
import WLMI.ThreadBits.Selected

/-! # Composing checks for optional returns and retained input handles -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace WLMI.ThreadBits
open History Height Height.Flow LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (Joint tree world)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u J j k g D m i s d e q : ℕ}
    {O : Origin K l r} {P Q : Policy}

variable {X Y Z : Type} {I : Twin.Link X X} {W : Twin.Link Y Y}
  {p : Jet K X (Option Y)} {q' : Jet K Y (Option Z)}

theorem JTrace.resume (L : Laws C) {x : Option Y}
    (h : ∀ y, x = some y → JTrace C k q' (W.repr y)) :
    JTrace C k (Test.resume q') ((Twin.opt W).repr x) := by
  intro ξ
  apply L.optRepr W x (C.free rfl)
  · exact C.out_fst _
  · intro _; exact C.free rfl
  intro y hy
  apply C.seq (C.free rfl)
  threadOut C
  exact h y hy ξ

theorem JTrace.bind (L : Laws C) {x : X} (ep : Joint C.link I (Twin.opt W) p p)
    (h : JTrace C k p (I.repr x))
    (hh : ∀ v : p.Space, ∀ y, out p x v = some y → JTrace C k q' (W.repr y)) :
    JTrace C k (Test.bind p q') (I.repr x) :=
  JTrace.link L ep h (fun v => JTrace.resume L (hh v))

theorem JTrace.retain {x : V} (h : JTrace C k p x) :
    JTrace C k (Test.retain p) x :=
  JTrace.follow _ h.carry (fun _ => C.free rfl)

end WLMI.ThreadBits
