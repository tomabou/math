import WLMI.ThreadBits.FitState

/-! # A queue update adds and subtracts only a presence flag -/
noncomputable section
namespace WLMI.ThreadBits.Fitting
open WLMI.History WLMI.Model WLMI.WeightBits
open WLMI.Twin (tree Value)
open WLMI.PivotBits.TraceCheck (plain cat fork choose)
variable {K X : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n m b c j i k t u s a d J : ℕ} {x y : V} {A B : Twin.Tree}

variable {t' a' : ℕ} {Book : Ball.Book K m n t a} {Line : Ball.Line K m n t' a'}
theorem lookup_ticket (h : Buffers.Plain Book) :
    plain (tree (Ball.lookCode Book).program) := by
  apply cat
  · iterate 5
      apply fork
      · rfl
    apply fork <;> apply cat _ h.peek <;> rfl
  · rfl

theorem changes_plain (hb : Buffers.Plain Book) (ht : SafeLine Line) :
    plain (tree (Ball.changeCode Book Line).program) := by
    have look := lookup_ticket hb
    apply fork
    · rfl
    · apply fork
      · apply fork
        · apply cat _ ht.change
          apply fork
          · rfl
          · apply fork
            · rfl
            · apply cat _ look
              rfl
        · apply cat
          · apply fork
            · apply cat
              · apply fork
                · rfl
                · apply Orders.branch
                  · apply choose
                    · apply cat _ look
                      rfl
                    all_goals rfl
                  all_goals rfl
              · rfl
            · apply Orders.branch
              · apply choose
                · apply cat _ look
                  rfl
                all_goals rfl
              all_goals rfl
          · rfl
      · rfl

theorem width_pair {D E : Twin.Tree} (h : RealAt 1 b (C.out D x).weight) :
    Width b (C.out (.pair A (.pair (.pair B D) E)) x) := by
  rw [C.out_pair,C.out_pair,C.out_pair]
  exact h

theorem adjust {D E : Twin.Tree}
    (h : RealAt 1 b (C.out A x).weight) :
    RealAt 1 (b+2) (C.out (.seq (.pair (.seq (.pair A
      (.branch D (.atom .one) (.atom .zero))) (.atom .add))
      (.branch E (.atom .one) (.atom .zero))) (.atom .sub)) x).weight := by
  rw [C.out_seq,C.out_pair,C.out_seq,C.out_pair,C.out_atom (o:=.sub) rfl,
    C.out_atom (o:=.add) rfl]
  exact (h.add (amount C D x)).sub (amount C E x)

theorem change (hb : Buffers.Plain Book) (ht : SafeLine Line)
    (hw : Width b x.snd.fst) :
    Provides C k (tree (Ball.changeCode Book Line).program) x (Width (b+2)) := by
  refine ⟨C.free (changes_plain hb ht),?_⟩
  apply width_pair
  apply adjust
  threadOut C
  exact hw

theorem rest (Book : Ball.Book K m n t a) (Line : Ball.Line K m n t' a') :
    Provides C k (tree (Ball.restCode Book Line).program) x (Width b) := by
  refine ⟨C.free rfl,?_⟩
  apply width_pair
  simp only [Model.Build.atom,Twin.tree,Twin.instruction,C.out_atom (o:=.zero) rfl]
  exact RealAt.zero _ _

theorem attach (Line : Ball.Line K m n t' a') (hb : Buffers.Plain Book)
    (hw : RealAt 1 b x.snd.snd.fst.snd.weight) :
    Provides C k (tree (Ball.attachCode Book Line).program) x (Width b) := by
  constructor
  · apply C.free
    apply fork _ rfl
    apply fork _ rfl
    apply cat _ hb.change
    rfl
  · unfold Width Ball.attachCode Model.Build.limit
    threadOut C
    exact hw

end WLMI.ThreadBits.Fitting
