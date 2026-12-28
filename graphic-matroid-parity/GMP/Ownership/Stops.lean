import GMP.Ownership.Live
import GMP.Shortcut.Full

/-!
# Live layouts of all four stopping tests

The public input transfers one endpoint array. Every attempted test
returns that array together with a newly computed Boolean mask and a
decision bit. On success the dispatcher keeps the mask. On failure
it passes the original array to the remaining code.

Each derivation below concerns the actual scalar syntax, including
the parent walks and the two-link updates in every greedy trial.
-/

namespace GMP.Execution.Ownership.Stops

open GMP.Screen

abbrev graph : Layout K GMP.Input := .pair .index (.table .index)
abbrev bits : Layout K (Array Bool) := .table .bit
abbrev answer : Layout K Screen.Answer := .pair graph bits
abbrev reply : Layout K (Screen.Answer × Bool) := .pair answer .bit

private abbrev context : Layout K Screen.Context := .pair graph .index
private abbrev work : Layout K Greedy.Working :=
  .pair (.pair (.table .index) (.table .index)) bits
private abbrev state : Layout K Screen.State := .pair context work

private theorem pairs : Reads Screen.pairs graph := by
  with_unfolding_all repeat' constructor

private theorem counted {Y : Type} {y : Layout K Y} {q : P Screen.Context Y}
    (h : Typed q context y) : Typed (.bind Screen.pairs q) graph y := by
  refine .bind pairs ?_
  simpa only [Screen.pairs,resultFormat,Layout.plain,context] using h

private theorem start :
    Typed (Screen.start (.fst (.fst .arg)) (.snd .arg)) context state := by
  with_unfolding_all repeat' constructor

/-- This is the same offer used in both directions and by the
restricted greedy scan in the last test. -/
private theorem offered :
    Typed (Screen.offer (.snd (.fst .arg))) (.pair .index state) state := by
  with_unfolding_all repeat' constructor

private theorem step : Typed Screen.step (.pair .index state) state := by
  refine .bind ?_ (.bind ?_ (.input ?_ offered))
  all_goals with_unfolding_all repeat' constructor

private theorem sweep : Typed Screen.sweep context state := by
  refine .pipe start (.loop ?_ step)
  with_unfolding_all repeat' constructor

theorem scan : Typed Screen.scan graph answer := by
  refine counted (.output sweep ?_)
  with_unfolding_all repeat' constructor

/-- Reverse greedy with the size test. -/
theorem size : Typed Screen.front graph reply := by
  refine .pipe scan ?_
  with_unfolding_all repeat' constructor

private theorem select (up : Bool) : Typed (SpanCheck.select up) graph state := by
  cases up <;> simp only [SpanCheck.select,Bool.false_eq_true,ite_false,ite_true]
  · exact counted sweep
  refine counted (.pipe start (.loop ?_ offered))
  with_unfolding_all repeat' constructor

private theorem inspect :
    Typed SpanCheck.inspectAll state (.pair state .bit) := by
  with_unfolding_all repeat' constructor

/-- Spanning in either order. -/
theorem spanning (up : Bool) : Typed (SpanCheck.front up) graph reply := by
  refine .output (.pipe (select up) inspect) ?_
  with_unfolding_all repeat' constructor

private abbrev trial : Layout K Enumerate.Work := .pair .index state
private abbrev holding : Layout K Enumerate.Holding := .pair (.pair bits .index) context

private theorem choose :
    Typed Enumerate.chooseLabel (.pair .index trial) state := by
  refine .branch ?_ (.input ?_ offered) ?_
  all_goals with_unfolding_all repeat' constructor

private theorem inspectTrial :
    Typed Enumerate.inspect (.pair .index trial) trial := by
  refine .bind ?_ (.input ?_ (.frame choose))
  all_goals with_unfolding_all repeat' constructor

private theorem restricted :
    Typed Enumerate.restricted (.pair .index context) (.pair context bits) := by
  refine .pipe (.frame start) (.output (.loop ?_ inspectTrial) ?_)
  all_goals with_unfolding_all repeat' constructor

private theorem score :
    Typed Enumerate.score (.pair .index context) holding := by
  refine .pipe restricted ?_
  with_unfolding_all repeat' constructor

private theorem revisit :
    Typed Enumerate.revisit (.pair .index holding) holding := by
  refine .input ?_ (.pipe (.frame (c := .pair bits .index) score) ?_)
  all_goals with_unfolding_all repeat' constructor

private theorem winner :
    Typed Enumerate.winner (.pair .index holding) holding := by
  refine .output (.loop ?_ (.input ?_ (.frame revisit))) ?_
  all_goals with_unfolding_all repeat' constructor

private theorem launch :
    Typed Enumerate.launch context (.pair .index holding) := by
  with_unfolding_all repeat' constructor

/-- The fixed cutoff may be chosen independently of the graph. -/
theorem enumeration (L : ℕ) : Typed (Enumerate.front L) graph reply := by
  refine counted (.branch ?_ (.pipe launch (.output winner ?_)) ?_)
  all_goals with_unfolding_all repeat' constructor

private theorem prepend {f : Shortcut.Check} {fs : List Shortcut.Check} {p : GraphicCode}
    (one : Typed f graph reply) (more : Typed (Shortcut.compile fs p) graph bits) :
    Typed (Shortcut.compile (f :: fs) p) graph bits := by
  rw [Shortcut.compile]
  refine .pipe one (.branch ?_ ?_ (.input ?_ more))
  all_goals with_unfolding_all repeat' constructor

/-- The four tests preserve any well-typed continuation's interface. -/
theorem compile (L : ℕ) {p : GraphicCode} (h : Typed p graph bits) :
    Typed (Shortcut.compile (Shortcut.tests L) p) graph bits := by
  have last : Typed (Shortcut.compile [] p) graph bits := by
    rw [Shortcut.compile]
    exact h
  exact prepend size (prepend (spanning false) (prepend (spanning true)
    (prepend (enumeration L) last)))

/-- Supply a closed continuation when only small graphs matter. -/
def fallback : GraphicCode :=
  .bind Screen.pairs (.alloc .bit (.snd .arg) (.lit .bit false))

theorem typed_fallback : Typed fallback graph bits := by
  with_unfolding_all repeat' constructor

/-- On every graph within the cutoff the continuation is never used. -/
theorem correct (L : ℕ) {n m : ℕ} (p : GraphicCode) (small : m ≤ L)
    (H : Instance (Fin n) (Fin m)) :
    H.Maximum (GMP.decode m ((Shortcut.compile (Shortcut.tests L) p).eval (GMP.encode H)).1) := by
  obtain ⟨z,_,_,best,run⟩ := Shortcut.small L H small
  rw [(Code.executes_iff ..).mp (run p)]
  exact best

end GMP.Execution.Ownership.Stops

