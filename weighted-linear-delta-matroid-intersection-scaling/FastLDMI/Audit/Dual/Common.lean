import FastLDMI.Audit.Dual.Search

/-!
# Common movements, including an uncapped trial

The trial on the middle branch may change the origin. Its postcondition
is used at the returned node, before interpreting the width and the raise.
-/

open Finset LDMI LDMI.Check
namespace FastLDMI.Audit.Dual
open Scaling Numeric Numeric.Dispatch Numeric.Dispatch.Engine Signed

variable {I K X : Type} {t m : ℕ} {l : Limits}
    {E : Engine t m I K X} {x y u v : Node t m X} {a c : Clock}
    {P : Mask m} {d : Fin m → ℕ} {z : Zone} {w : Window} {r : Route m}

inductive CommonRun (l : Limits) (E : Engine t m I K X) (z : Zone) (P : Mask m) :
    Arrows t m X where
  | go {x u v y d a b c}
      (trial : E.Trial z P x u d a) (up : E.Up P false d u v b)
      (aligned : E.Align v y c) (checked : Shift l E u d v)
      (out : Frame l E y) : CommonRun l E z P x y (a+b+c)

theorem CommonRun.run (h : CommonRun l E z P x y a) : E.Common z P x y a := by
  cases h with | go t u g => exact .go t u g

theorem CommonRun.last (h : CommonRun l E z P x y a) : Frame l E y := by
  cases h; assumption

variable [Fintype I] [DecidableEq I] [Field K]
    {A : Mat (Axes (Fin t) I) K} {b : I → ℤ}

variable {C : Dynamic.Cache t m X} {rate fee : ℕ}
    (ops : E.Access A b C rate fee)

include ops

theorem ask_safe (g : E.Good x A b) (ready : C.ready z x)
    (room : C.height x ≤ E.peak) (low : z.high = false) (safe : Safe l (E.snap x))
    (q : Query E.data x.tree (E.face x) P false z.cap)
    (run : E.Ask P false z.cap x y d a) : Safe l (E.snap y) := by
  obtain ⟨u,j,t,_,f,_⟩ := ops.call_ask g ready room low q
  obtain ⟨rfl,rfl,rfl⟩ := run.unique ops.det t
  change Safe l ((E.views.face u).snap x.tree)
  rw [f]
  exact safe

theorem trial_safe (g : E.Normal x A b) (active : C.active z x)
    (room : C.height x ≤ E.peak) (safe : Safe l (E.snap x))
    (q : Query E.data x.tree (E.face x) P false z.cap)
    (run : E.Trial z P x y d a) : Safe l (E.snap y) := by
  cases run with
  | unit => exact safe
  | small low cap test =>
    have ready : C.ready z _ := ⟨active,by simp [Zone.marked,cap]⟩
    exact ask_safe ops g.toGood ready room low safe q (by rw [cap]; exact test)
  | @medium x v p L y d a low cap prepare test =>
    obtain ⟨u,j,h,ok,op,ready,ht,_⟩ :=
      ops.prepare g active room low cap (q.proper L cap) q.stopped
    obtain ⟨rfl,rfl⟩ := ops.det h prepare
    obtain ⟨val,live,stop⟩ := g.valid.open_cache op
    have ok' : E.Good ⟨x.tree,u⟩ A b := ⟨ok,val⟩
    have q' : Query E.data x.tree (E.views.face u) P false z.cap := by
      refine ⟨?_,stop q.stopped,q.proper,q.long,?_⟩
      · rw [live]; exact q.ready
      · rw [live]; exact q.chosen
    exact ask_safe ops ok' ready (ht.trans room) low (safe.open op) q' (by rw [cap]; exact test)

theorem common (budget : DataBound l b) (g : E.Normal x A b)
    (active : C.active z x) (room : C.height x ≤ E.peak)
    (safe : Safe l (E.snap x)) (since : Since l b (E.snap x))
    (q : Query E.data x.tree (E.face x) P false z.cap)
    (unit : z.high = true → z.cap = some 1) (run : E.Common z P x y a) :
    CommonRun l E z P x y a := by
  obtain ⟨u,j,d,k,t,tr,ready,ht,_⟩ := ops.trial g active room q unit
  have gu : E.Good ⟨x.tree,u⟩ A b := ⟨tr.stored,tr.valid⟩
  have fu := frame budget gu (trial_safe ops g active room safe q t) (since tr.events)
  obtain ⟨v,w,up,ok,eq,_,on,ht',_⟩ :=
    ops.call_raise gu ready (ht.trans room) tr.query tr.width unit
  obtain ⟨gv,bound⟩ := shift budget fu gu tr.query tr.width ok eq
  dsimp only at ht'
  have lim : Dynamic.rise E.data.M z ≤ 2*E.data.M := by unfold Dynamic.rise; split <;> omega
  obtain ⟨y',c,al,_,out,norm,_⟩ := ops.active_align gv on (ht'.trans (Nat.add_le_add (ht.trans room) lim))
  obtain ⟨rfl,rfl⟩ := run.unique ops.det (.go t up al)
  exact .go t up al bound (align bound.after out norm)

end FastLDMI.Audit.Dual
