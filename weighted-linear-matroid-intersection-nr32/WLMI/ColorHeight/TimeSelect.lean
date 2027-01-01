import WLMI.ColorHeight.DigitCore
import WLMI.ColorHeight.TimeJets

/-! # Inverting a false conditional in the actual threaded trace -/
noncomputable section
namespace WLMI.ThreadBits
open History BodyHeight Model PivotBits.TraceCheck LV
open Twin (tree Link)
variable {K X Y : Type} [Field K] [DecidableEq K] {k a : ℕ}
    {C : Machine K} {x : V} {p r b : Twin.Tree}

def PullFalse (C : Machine K) : Prop :=
  ∀ {k p b r x}, C.safe k (.branch p b r) x → (C.out p x).flag = false → C.safe k r x

namespace PullFalse

theorem raw (h : OK k (.branch p b r) x) (e : (out p x).flag = false) : OK k r x := by
  intro u hu
  apply h u
  unfold ev
  rw [observe,events_bind,ev_delay,List.mem_append]
  right
  split
  · rename_i h'; exact False.elim (Bool.false_ne_true (e.symm.trans h'))
  exact hu

theorem native : PullFalse nativeMachine := raw

theorem threaded {R : Runtime K} (H : Checks R) : PullFalse H.machine := by
  intro k p b r x hp e
  change OK (H.fee k) (compile R.gates R.U (.branch p b r)) (.prod R.load x) at hp
  rw [compile] at hp
  apply Pull.delay_raw (n:=2)
  apply raw (Pull.delay_raw hp)
  rw [wrap,delay_out]
  exact e

open Digits

theorem branch (P : Pull C) (F : PullFalse C) {I : Link X X}
    {f : X → Bool} (c : Build K f a) (hc : Twin.Program C.link I Twin.same c.program c.program)
    (p q : Jet K X Y) (x : X) (u : p.Space) (v : q.Space)
    (ok : Digits.Good C k I (Jet.branch c p q) x (u,v)) (he : f x = false) :
    Digits.Good C k I q x v := by
  change C.safe k (.branch (.seq (.atom .fst) (tree c.program))
    (.seq (.pair (.atom .fst) (.seq (.atom .snd) (.atom .fst))) (tree p.body))
    (.seq (.pair (.atom .fst) (.seq (.atom .snd) (.atom .snd))) (tree q.body)))
    (.prod (I.repr x) (.prod (encode p.tape u) (encode q.tape v))) at ok
  have hh := F ok (by
    rw [C.out_seq,C.out_fst]
    exact
    congrArg Twin.Value.flag ((C.repr (p:=c) hc x).trans (congrArg Twin.same.repr he)))
  have hq := (P.seq hh).2
  rw [C.out_pair,C.out_seq,C.out_fst,C.out_snd,C.out_snd] at hq
  exact hq

end PullFalse
end WLMI.ThreadBits
