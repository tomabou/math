import WLMI.ThreadBits.FitTicket

/-! # Two nonlinear products at each test of forest growth -/
noncomputable section
namespace WLMI.ThreadBits.Fitting
open WLMI.History WLMI.Model WLMI.WeightBits
open WLMI.Twin (tree Value)
open WLMI.PivotBits.TraceCheck (plain cat fork choose)
variable {K X : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n m b c j i k t u s a d J : ℕ} {x y : V} {A B : Twin.Tree}

variable {t' a' : ℕ} {Book : Ball.Book K m n t a} {Line : Ball.Line K m n t' a'}
variable {D E U : Twin.Tree}

theorem front (h : RealAt 1 b (C.out D x).snd.weight) :
    RealAt 1 b (C.out (.pair A (.pair B (.pair D E))) x).snd.snd.fst.snd.weight := by
  rw [C.out_pair,Value.snd,C.out_pair,Value.snd,C.out_pair,Value.fst]
  exact h

theorem check (Line : Ball.Line K m n t' a') (hb : Buffers.Plain Book) :
    Provides C k (tree (Ball.checkCode Book Line).program) x (Width b) := by
  apply Provides.branch
  · apply C.free
    apply choose _ rfl rfl
    apply cat _ hb.peek
    rfl
  · apply Provides.seq _ (C.free rfl)
    apply rest
  · apply Provides.seq _ (C.free rfl)
    apply attach Line hb
    apply front
    threadOut C
    rw [C.out_atom (o:=.zero) rfl]
    exact RealAt.zero _ _

theorem enter (L : Laws C) (R : FitLaws C) (Line : Ball.Line K m n t' a')
    (hb : Buffers.Plain Book) :
    Provides C k (tree (Ball.enterCode Book Line).program) x (Step b) := by
  apply Provides.option L R (C.free rfl)
  · exact right C rfl
  · intro y; exact (check Line hb).left


def volume (A B D : Twin.Tree) : Twin.Tree :=
  .seq (.pair A (.seq (.pair B D) (.atom .rtimes))) (.atom .add)

theorem volume_safe (L : Laws C) (ha : plain A) (hb : plain B) (hd : plain D)
    (hw : RealAt 1 b (C.out D x).weight) (hk : b ≤ k) :
    C.safe k (volume A B D) x :=
  C.seq (C.pair (C.free ha) (mul_safe L (C.free hb) (C.free hd)
    (.inr (realPrice (integral hw) hk)))) (C.free rfl)

theorem test (L : Laws C) (ha : plain A) (hb : plain B) (hd : plain D)
    (he : plain E) (hu : plain U) (hw : RealAt 1 b (C.out D x).weight)
    (hr : Priced k (C.out U x)) (hk : b ≤ k) :
    C.safe k (.seq (.pair E (.seq (.pair U (volume A B D)) (.atom .rtimes))) (.atom .le)) x :=
  C.seq (C.pair (C.free he) (mul_safe L (C.free hu)
    (volume_safe L ha hb hd hw hk) (.inl hr))) (C.free rfl)

theorem decide (L : Laws C) (Line : Ball.Line K m n t' a')
    (hb : Buffers.Plain Book) (hr : Rate k x.fst.fst) (hw : Width b x.fst.snd) (hk : b ≤ k) :
    Provides C k (tree (Ball.decideCode Book Line).program) x (Width b) := by
  apply Provides.branch
  · apply test L rfl rfl rfl rfl rfl _ _ hk
    · threadOut C; exact hw
    · threadOut C; exact hr
  · apply Provides.seq _ (C.free rfl)
    apply rest
  · apply Provides.seq
    · apply attach Line hb
      apply front
      threadOut C
      exact hw
    · iterate 3
        apply C.pair (C.free rfl)
      apply C.pair _ (C.free rfl)
      apply C.pair (C.free rfl)
      apply C.pair (C.free rfl)
      apply C.pair _ (C.free rfl)
      apply volume_safe L rfl rfl rfl _ hk
      threadOut C
      exact hw

end WLMI.ThreadBits.Fitting
