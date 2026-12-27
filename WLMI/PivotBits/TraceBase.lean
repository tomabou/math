import WLMI.PivotBits.Fallback
import WLMI.BodyHeight.Lengths
import WLMI.Uniformity.TwinBase

/-! # Nonlinear charges on concrete rational instruction trees -/
noncomputable section
namespace WLMI.PivotBits.TraceCheck
open WLMI.Twin WLMI.History WLMI.BodyHeight WLMI.WeightBits
variable {k r n : ℕ} {x : V} {a b c : Twin.Tree}

def OK (k : ℕ) (a : Twin.Tree) (x : V) :=
  ∀ e ∈ ev a x, charge e.1 e.2 ≤ 2^k

def light : Instruction → Bool
  | .nmul | .rtimes | .rinv | .kinv | .kmul => false
  | _ => true

def plain : Twin.Tree → Bool
  | .atom o => light o
  | .seq a b | .pair a b => plain a && plain b
  | .table _ a | .alarm _ a => plain a
  | .branch a b c | .option a b c | .sum a b c | .unwind a b c =>
      plain a && plain b && plain c
  | .stream _ a b | .fold _ a b | .repeatUntil _ a b => plain a && plain b

theorem plain.atoms (h : plain c = true) : Atoms (fun o => light o = true) c := by
  induction c with
  | atom o => exact h
  | seq _ _ i j | pair _ _ i j | stream _ _ _ i j | fold _ _ _ i j | repeatUntil _ _ _ i j =>
    rw [plain,Bool.and_eq_true] at h
    exact ⟨i h.1,j h.2⟩
  | branch _ _ _ i j k | option _ _ _ i j k | sum _ _ _ i j k | unwind _ _ _ i j k =>
    rw [plain,Bool.and_eq_true,Bool.and_eq_true] at h
    exact ⟨i h.1.1,j h.1.2,k h.2⟩
  | table _ _ i | alarm _ _ i => exact i h

theorem free (h : plain c = true) : OK k c x := by
  rintro ⟨o,y⟩ he
  have hh : light o = true := (plain.atoms h).seen x _ he
  cases o <;> first | exact Nat.zero_le _ | cases hh

theorem atom {o : Instruction} (h : charge o x ≤ 2^k) : OK k (.atom o) x := by
  intro e he
  rw [ev_atom,List.mem_singleton] at he
  subst e
  exact h

theorem seq (ha : OK k a x) (hb : OK k b (out a x)) : OK k (.seq a b) x := by
  intro e he
  rw [ev_seq,List.mem_append] at he
  exact he.elim (ha e) (hb e)

theorem pair (ha : OK k a x) (hb : OK k b x) : OK k (.pair a b) x := by
  intro e he
  rw [ev_pair,List.mem_append] at he
  exact he.elim (ha e) (hb e)

theorem branch (ha : OK k a x) (hb : OK k b x) (hc : OK k c x) :
    OK k (.branch a b c) x := by
  intro e he
  unfold ev at he
  rw [observe,events_bind,ev_delay,List.mem_append] at he
  rcases he with he|he
  · exact ha e he
  split at he
  · exact hb e he
  · exact hc e he

theorem opt (ha : OK k a x) (hb : OK k b x)
    (hc : ∀ y, (out a x).maybe = some y → OK k c (.prod x y)) :
    OK k (.option a b c) x := by
  intro e he
  unfold ev at he
  rw [observe,events_bind,ev_delay,List.mem_append] at he
  rcases he with he|he
  · exact ha e he
  split at he
  · exact hb e he
  · rename_i y hy
    exact hc y hy e he

theorem filling {f : Fin n → Journal V}
    (h : ∀ i, ∀ e ∈ (f i).events, charge e.1 e.2 ≤ 2^k) :
    ∀ e ∈ (Journal.fill n f).events, charge e.1 e.2 ≤ 2^k := by
  induction n with
  | zero => simp only [Journal.fill,ev_delay,Journal.events,List.not_mem_nil,false_implies,implies_true]
  | succ n ih =>
    intro e he
    rw [Journal.fill,ev_delay,events_bind,events_bind,Journal.events,List.append_nil,
      List.mem_append] at he
    exact he.elim (h 0 e) (ih (f:=fun i => f i.succ) (fun i => h i.succ) e)

theorem table (h : ∀ i : Fin n, OK k a (.prod x (.nat i.val))) : OK k (.table n a) x := by
  intro e he
  unfold ev at he
  rw [observe,events_bind,Journal.events,List.append_nil] at he
  exact filling (f:=fun i : Fin n => observe a (.prod x (.nat i.val))) h e he

theorem repeat_log {I : V → Prop} {f : V → Journal (V ⊕ V)} (n : ℕ)
    (hi : I x) (hs : ∀ y, I y → ∀ e ∈ (f y).events, charge e.1 e.2 ≤ 2^k)
    (ht : ∀ y, I y → ∀ z, (f y).erase.eval.1 = .inl z → I z) :
    ∀ e ∈ (Journal.repeatLog f n x).events, charge e.1 e.2 ≤ 2^k := by
  induction n generalizing x with
  | zero => simp only [Journal.repeatLog,ev_delay,Journal.events,List.not_mem_nil,false_implies,implies_true]
  | succ n ih =>
    intro e he
    rw [Journal.repeatLog,ev_delay,events_bind,List.mem_append] at he
    rcases he with he|he
    · exact hs x hi e he
    split at he
    · rename_i z hz
      exact ih (ht x hi z hz) e he
    · rw [ev_delay,Journal.events] at he
      contradiction

theorem bounded (I : V → Prop) (ha : OK k a x) (hi : I (out a x))
    (hb : ∀ y, I y → OK k b (.prod x y))
    (hs : ∀ y, I y → ∀ z, (out b (.prod x y)).out = .inl z → I z) :
    OK k (.repeatUntil n a b) x := by
  intro e he
  unfold ev at he
  rw [observe,events_bind,ev_delay,events_bind,Journal.events,List.append_nil,List.mem_append] at he
  rcases he with he|he
  · exact ha e he
  let f := fun y => Journal.bind (observe b (.prod x y)) fun p => Journal.done p.out
  apply repeat_log (f:=f) n hi _ _ e he
  · intro y hy
    unfold f
    rw [events_bind,Journal.events,List.append_nil]
    exact hb y hy
  · intro y hy z hz
    unfold f at hz
    rw [result_bind] at hz
    exact hs y hy z hz

theorem repr {X Y : Type} {f : X → Y} {t : ℕ} {p : Model.Build ℚ f t}
    {I : Link X X} {J : Link Y Y}
    (hp : Twin.Program (base (@Eq ℚ)) I J p.program p.program) (x : X) :
    out (tree p.program) (I.repr x) = J.repr (f x) := by
  unfold out
  rw [erase_observe,hp.erased]
  exact congrArg J.repr (p.spec x).1

end WLMI.PivotBits.TraceCheck
