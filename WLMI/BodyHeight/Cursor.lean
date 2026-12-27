import WLMI.BodyHeight.Lengths
import WLMI.BodyHeight.Simple

/-!
# A scalar invariant across the forest growth loop

The rate is stored in the immutable context. The fluctuating width in
the mutable cursor requires a separate first-level additive certificate.
-/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits
variable {w : Fin n → ℚ} {u d : ℕ} {L : List Event} {x y : V} {a b c : Twin.Tree}
  {P : List Event → V → Prop}

structure Produces (w : Fin n → ℚ) (u d : ℕ) (L : List Event) (c : Twin.Tree) (x : V)
    (P : List Event → V → Prop) : Prop where
  safe : Segment w u d (L ++ ev c x)
  result : P (L ++ ev c x) (out c x)

theorem Produces.seq (h : Produces w u d (L ++ ev a x) b (out a x) P) :
    Produces w u d L (.seq a b) x P := by
  refine ⟨h.safe.seq,?_⟩
  rw [ev_seq,out_seq,←List.append_assoc]
  exact h.result

theorem Produces.branch
    (ha : Produces w u d (L ++ ev c x) a x P)
    (hb : Produces w u d (L ++ ev c x) b x P) :
    Produces w u d L (.branch c a b) x P := by
  have he : ev (.branch c a b) x =
      ev c x ++ (if (out c x).flag then ev a x else ev b x) := by
    unfold ev out
    rw [observe,events_bind,ev_delay]
    split <;> rfl
  constructor
  · rw [he,←List.append_assoc]
    split
    · exact ha.safe
    · exact hb.safe
  · rw [he,out_branch,←List.append_assoc]
    split
    · exact ha.result
    · exact hb.result

theorem Produces.option
    (ha : Produces w u d (L ++ ev c x) a x P)
    (hb : ∀ y, Produces w u d (L ++ ev c x) b (.prod x y) P) :
    Produces w u d L (.option c a b) x P := by
  constructor
  · unfold ev
    rw [observe,events_bind,ev_delay,←List.append_assoc]
    split
    · exact ha.safe
    · exact (hb _).safe
  · unfold ev out
    rw [observe,events_bind,ev_delay,result_bind,out_delay,←List.append_assoc]
    split
    · exact ha.result
    · exact (hb _).result

def Width (w : Fin n → ℚ) (u : ℕ) (L : List Event) (x : V) :=
  Additive w u L x.snd.fst.snd

def More (w : Fin n → ℚ) (u : ℕ) (L : List Event) (x : V) :=
  ∀ y, x.out = .inl y → Width w u L y

def RateArg (w : Fin n → ℚ) (u d : ℕ) (L : List Event) (x : V) :=
  Args (Level w u L d) x.fst.snd.snd

theorem Width.extend (h : Width w u L y) (R : List Event) : Width w u (L++R) y :=
  Additive.extend h R

theorem RateArg.extend (h : RateArg w u d L x) (R : List Event) : RateArg w u d (L++R) x :=
  Args.extend h R

theorem Produces.left (h : Produces w u d L c x (Width w u)) :
    Produces w u d L (.seq c (.atom .left)) x (More w u) := by
  refine ⟨h.safe.finish trivial,?_⟩
  rw [out_seq,out_atom,ev_seq,←List.append_assoc]
  intro y hy
  change Sum.inl (out c x) = (Sum.inl y : V ⊕ V) at hy
  rw [←Sum.inl.inj hy]
  exact h.result.extend _

theorem Produces.right (h : Tame w u d c) (hs : Segment w u d L) :
    Produces w u d L (.seq c (.atom .right)) x (More w u) := by
  refine ⟨(h.after hs _).finish trivial,?_⟩
  rw [out_seq,out_atom]
  intro y hy
  contradiction

def Turn (w : Fin n → ℚ) (u d : ℕ) (c : Twin.Tree) :=
  ∀ L x y, Segment w u d L → RateArg w u d L x → Width w u L y →
    Produces w u d L c (.prod x y) (More w u)

def advance (c : Twin.Tree) (x y : V) : Journal (V ⊕ V) :=
  Journal.bind (observe c (.prod x y)) fun p => Journal.done p.out

theorem Turn.loop (h : Turn w u d c) (k : ℕ) (hs : Segment w u d L)
    (hr : RateArg w u d L x) (hw : Width w u L y) :
    Segment w u d (L ++ (Journal.repeatLog (advance c x) k y).events) := by
  induction k generalizing y L with
  | zero =>
    rw [Journal.repeatLog,ev_delay,Journal.events,List.append_nil]
    exact hs
  | succ k ih =>
    rw [Journal.repeatLog,ev_delay,events_bind]
    unfold advance
    rw [events_bind,result_bind,Journal.events,List.append_nil,←List.append_assoc]
    have hy := h L x y hs hr hw
    split
    · next z hz => exact ih hy.safe (hr.extend _) (hy.result z hz)
    · rw [ev_delay,Journal.events,List.append_nil]
      exact hy.safe

theorem Turn.repeat (h : Turn w u d c) (k : ℕ) (hr : RateArg w u d L x)
    (ha : Produces w u d L a x (Width w u)) :
    Segment w u d (L ++ ev (.repeatUntil k a c) x) := by
  unfold ev
  rw [observe,events_bind,ev_delay,events_bind,Journal.events,List.append_nil,←List.append_assoc]
  exact h.loop k ha.safe (hr.extend _) ha.result

end WLMI.BodyHeight
