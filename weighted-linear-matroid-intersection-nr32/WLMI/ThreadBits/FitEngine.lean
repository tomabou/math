import WLMI.ThreadBits.FitGrow

/-! # Bounded repeat preserves two additive bits per turn of the sparse forest -/
noncomputable section
namespace WLMI.ThreadBits.Fitting
open WLMI.History WLMI.Model WLMI.WeightBits
open WLMI.Twin (tree Value)
open WLMI.PivotBits.TraceCheck (plain cat fork choose)
variable {K X : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n m b c j i k t u s a d J : ℕ} {x y : V} {A B : Twin.Tree}

variable {t' a' : ℕ} {Book : Ball.Book K m n t a} {Line : Ball.Line K m n t' a'}
theorem grow (L : Laws C) (R : FitLaws C) (hb : Buffers.Plain Book) (ht : SafeLine Line)
    (hr : Rate k x.fst) (hw : Width b x.snd) (hk : b ≤ k) :
    Provides C k (tree (Ball.growCode Book Line).program) x (Width b) := by
  apply Provides.option L R
  · exact C.seq (C.free rfl) (C.free ht.best)
  · apply Provides.seq _ (C.free rfl)
    apply rest
  · intro y; exact decide L Line hb hr hw hk

theorem fresh (L : Laws C) (R : FitLaws C) (hb : Buffers.Plain Book) (ht : SafeLine Line)
    (hr : Rate k x.fst) (hw : Width b x.snd) (hk : b ≤ k) :
    Provides C k (tree (Ball.freshStepCode Book Line).program) x (Step b) := by
  apply Provides.branch (C.free rfl)
  · exact (grow L R hb ht hr hw hk).left
  · apply Provides.seq _ (C.free rfl)
    exact enter L R Line hb

theorem action (L : Laws C) (R : FitLaws C) (hb : Buffers.Plain Book) (ht : SafeLine Line)
    (hr : Rate k x) (hw : Width b y) (hk : b+2 ≤ k) :
    Provides C k (tree (Ball.actionCode Book Line).program) (.prod x y) (Step (b+2)) := by
  apply Provides.option L R (C.free rfl)
  · exact fresh L R hb ht hr (hw.more (by omega)) hk
  · intro z
    apply Provides.left
    apply Provides.seq _ (C.free rfl)
    apply change hb ht
    threadOut C
    exact hw

theorem boot (Line : Ball.Line K m n t' a') (hb : Buffers.Plain Book) :
    Provides C k (tree (Ball.startCode Book Line).program) x (Width b) := by
  apply Provides.seq
  · apply rest
  · apply C.pair (C.free rfl)
    apply C.pair _ (C.free rfl)
    exact C.seq (C.free rfl) (C.free hb.make)


theorem partition (L : Laws C) (R : FitLaws C) (hb : Buffers.Plain Book) (ht : SafeLine Line)
    (hr : Priced k x.snd.snd) (hk : 2*Ball.fuel m n ≤ k) :
    C.safe k (tree (Ball.partitionCode Book Line).program) x := by
  apply C.seq
  · exact C.pair (C.free rfl) (C.seq (C.free rfl) (C.free ht.make))
  apply C.seq _ (C.free hb.unload)
  apply L.option
  · apply L.repeatUntil (fun i => Width (k-2*i))
    · exact (boot (b:=0) Line hb).check
    · exact (boot (k:=k) Line hb).result
    intro i hi y hy
    have hh : 2*(i+1) ≤ k := Nat.le_trans (Nat.mul_le_mul_left _ hi) hk
    have hz := action L R hb ht (x:=C.out (tree (Ball.initCode (K:=K) Line).program) x)
      (by
        unfold Ball.initCode Build.limit Rate
        threadOut C
        exact hr) hy (by omega : k-2*(i+1)+2 ≤ k)
    refine ⟨hz.check,?_⟩
    intro z he
    exact (hz.result z he).more (by omega)
  · intro _
    exact C.seq (C.free rfl) (C.free hb.make)
  · intro _ _
    exact C.free rfl

def Engine (C : Machine K) (k : ℕ) (P : Ball.Engine K m n J) :=
  ∀ x, Priced k x.snd.snd → C.safe k (tree P.code.program) x

theorem engines (L : Laws C) (R : FitLaws C) (J : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hm' : m ≤ 2^J) (hn' : n ≤ 2^J) (hk : 2*Ball.fuel m n ≤ k) :
    Engine C k (Ball.engine J hm hn hm' hn') :=
  fun _ h => partition L R (Buffers.balanced J hm hm') (selector J hn hn') h hk

end WLMI.ThreadBits.Fitting
