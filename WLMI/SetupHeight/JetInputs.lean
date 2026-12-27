import WLMI.SetupHeight.Prefix
import WLMI.SetupHeight.TallOperations

/-! # Deterministic initial transformations of a timed candidate -/
noncomputable section
namespace WLMI.Setup
open History Twin BodyHeight WeightBits PivotBits.TraceCheck LV TallBits
variable {X Y Z : Type} {k t u m : ℕ}

theorem limited_input {f : X → Y} (p : Jet ℚ Y Z) (A : Model.Build ℚ f u)
    {x y : V} (h : OK k (tree A.program) x) (he : out (tree A.program) x = y)
    (hp : Limited k t p y) : Limited k t (p.input A) x := by
  intro ξ
  apply alarm_seq
  · exact PivotBits.TraceCheck.pair (PivotBits.TraceCheck.seq
      (PivotBits.TraceCheck.free rfl) h) (PivotBits.TraceCheck.free rfl)
  erw [out_pair,out_seq]
  change OK k _ (.prod (out (tree A.program) x) _)
  rw [he]
  exact hp ξ

theorem limited_typed {f : X → Y} (p : Jet ℚ Y Z) (A : Model.Build ℚ f u)
    {I : Link X X} {J : Link Y Y} (hA : Twin.Program eqQ I J A.program A.program)
    (x : X) (h : OK k (tree A.program) (I.repr x))
    (hp : Limited k t p (J.repr (f x))) : Limited k t (p.input A) (I.repr x) :=
  limited_input p A h (build_out A hA x) hp

theorem stream_any {X Y : Type} (f : X → Journal (Y × X))
    (hf : ∀ y, ∀ e ∈ (f y).events, charge e.1 e.2 ≤ 2^k)
    (n : ℕ) (x : X) :
    ∀ e ∈ (Journal.stream f n x).events, charge e.1 e.2 ≤ 2^k := by
  induction n generalizing x with
  | zero => intro _ h; cases h
  | succ n ih =>
    intro e he
    rw [Journal.stream,ev_delay,events_bind,events_bind,Journal.events,List.append_nil,
      List.mem_append] at he
    exact he.elim (hf x _) (ih _ _)

theorem stream_site {a b : Twin.Tree} {x : V} (ha : OK k a x)
    (hb : ∀ y, OK k b (.prod x y)) (n : ℕ) : OK k (.stream n a b) x := by
  intro e he
  unfold ev at he
  rw [observe,events_bind,ev_delay,events_bind,Journal.events,List.append_nil,
    List.mem_append] at he
  rcases he with h|h
  · exact ha _ h
  refine stream_any _ ?_ _ _ _ h
  intro z f hf
  rw [events_bind,Journal.events,List.append_nil] at hf
  exact hb z _ hf

end WLMI.Setup
