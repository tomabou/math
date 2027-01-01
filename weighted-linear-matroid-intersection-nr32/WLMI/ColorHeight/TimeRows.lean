import WLMI.ColorHeight.TimeUndo
import WLMI.ColorHeight.DigitCore

/-! # Price rows at the entry and exit of the adaptive blocking routine -/
noncomputable section
namespace WLMI.ThreadBits.Digits.RealTime
open Model LV BodyHeight WeightBits
open Twin (Link tree)
variable {K : Type} [Field K] [DecidableEq K]
    {k q w n d l m : ℕ} {C : Machine K} {s : WeightBits.State q}
set_option maxHeartbeats 600000

abbrev station (C : Machine K) (n d : ℕ) :=
  Twin.pair (header n) (Twin.pair
    (Twin.pair (labels n (n+n)) (Twin.pair (table C n d) (table C (n+n) d)))
    (Twin.same (A:=ℕ)))
abbrev data (C : Machine K) (n d l : ℕ) :=
  Twin.pair (alpha C l) (Twin.pair (grid (n+n)) (station C n d))
abbrev blend (C : Machine K) (n d l : ℕ) :=
  Twin.pair (data C n d l) (header n)

abbrev Holds {X : Type} (s : WeightBits.State q) (I : Link X X) (x : X) : Prop :=
  RealLeaves s.den s.bound (I.repr x)

theorem move (s : WeightBits.State q) (m : ℕ) : Ext s m (bump s m) :=
  ⟨Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _,1,m,by simp [bump,Nat.one_le_pow]⟩

theorem up {x : ℝ} (hx : RealAt s.den s.bound x) (m : ℕ) :
    RealAt s.den (s.bound+m) (x+m) := by
  induction m with
  | zero => simpa
  | succ m ih =>
    have h := RealAt.one (s.small.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ m)))
    rw [Nat.cast_succ,← add_assoc x,← Nat.add_assoc]
    exact ih.add h

theorem jump {x y : Portal.Header n} (h : Increases m x y) (hx : Holds s (header n) x) :
    Holds (bump s m) (header n) y := by
  have ha : Rows s x.2.1.1 := Rows.ofArray (Args.snd hx).fst.fst
  have hb : Rows s x.2.1.2 := Rows.ofArray (Args.snd hx).fst.snd
  have hc : Rows s x.cost := Rows.ofArray (Args.snd hx).snd.snd
  have hy : Rows (bump s m) y.2.1.2 := by
    intro i
    obtain ⟨a,ha,he⟩ := h.right i
    rw [he]
    obtain ⟨z,hz,hv⟩ := up (s:=s) (hb i) a
    exact ⟨z,hz,hv.mono (Nat.add_le_add_left ha _)⟩
  have hh : Rows (bump s m) y.2.1.1 := h.left.symm ▸ ha.more m
  have hu : Rows (bump s m) y.cost := h.cost.symm ▸ hc.more m
  exact .prod (.prod (label_leaves y.1.1) (label_leaves y.1.2))
    (.prod (.prod hh.array hy.array)
      (.prod (.prod (natural_leaves y.a) (.prod (natural_leaves y.b) (natural_leaves y.c))) hu.array))

theorem data_leaves (D : Ledger C k q w) (x : Rounds.Data K n d l)
    (hw : Rows s x.2.1) (hv : Holds s (header n) x.2.2.1) :
    Holds s (data C n d l) x :=
  .prod (.array fun i => D.scalar (x.1 i)) (.prod hw.array (.prod hv
    (.prod (.prod (label_leaves x.2.2.2.1.1) (.prod (table_leaves (s:=s) D x.2.2.2.1.2.1)
      (table_leaves (s:=s) D x.2.2.2.1.2.2))) (.nat (RealAt.zero ..)))))

end WLMI.ThreadBits.Digits.RealTime
