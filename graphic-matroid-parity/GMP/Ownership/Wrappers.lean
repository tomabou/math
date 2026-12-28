import GMP.Ownership.Reduction
import GMP.Adaptive.Success

/-!
# Typing the adaptive stopping rule

A scalar bound determines which code to run. Both branches use the
same layout and leave the representative array alone until lifting.
-/

namespace GMP.Execution.Ownership.Wrappers
open GMP.Screen Stops

private theorem replace_branch {X Y : Type} {before after : ScalarTerm K X Bool}
    {p q : P X Y} {x : Layout K X} {y : Layout K Y}
    (prior : Typed (.branch before p q) x y) (test : Reads after x) :
    Typed (.branch after p q) x y := by
  cases prior with
  | branch _ yes no => exact .branch test yes no

/-- A change of test leaves both continuations in place. -/
theorem replace_guard {X Y Z : Type} {t : ScalarTerm K X Y}
    {before after : ScalarTerm K (X × Y) Bool} {p q : P (X × Y) Z}
    {x : Layout K X} {z : Layout K Z}
    (prior : Typed (.bind t (.branch before p q)) x z)
    (test : Reads after (.pair x (Layout.plain (resultFormat t)))) :
    Typed (.bind t (.branch after p q)) x z := by
  cases prior with
  | bind first rest => exact .bind first (replace_branch rest test)

/-- The rebased comparison has exactly the same typed search. -/
theorem last : Typed Adaptive.last graph reply := by
  refine replace_guard (before := .idx .le (.snd .arg) (Screen.number 0))
    (Stops.enumeration 0) ?_
  with_unfolding_all repeat' constructor

/-- Any number of stopping checks can be composed this way. -/
theorem dispatch {fs : List Shortcut.Check} {p : GraphicCode}
    (each : ∀ f ∈ fs, Typed f graph reply) (h : Typed p graph bits) :
    Typed (Shortcut.compile fs p) graph bits := by
  induction fs with
  | nil =>
    rw [Shortcut.compile]
    exact h
  | cons f fs ih =>
    rw [Shortcut.compile]
    refine .pipe (each f (.head _)) (.branch ?_ ?_ (.input ?_ (ih ?_)))
    · with_unfolding_all repeat' constructor
    · with_unfolding_all repeat' constructor
    · with_unfolding_all repeat' constructor
    exact fun g hg => each g (.tail _ hg)

theorem allTests {p : GraphicCode} (h : Typed p graph bits) :
    Typed (Shortcut.compile Adaptive.allTests p) graph bits := by
  refine dispatch ?_ h
  intro f hf
  simp only [Adaptive.allTests,Shortcut.stages,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact Stops.size
  · exact Stops.spanning false
  · exact Stops.spanning true
  exact last

abbrev measured : Layout K Adaptive.Context := .pair .index saved

theorem prepare : Typed Adaptive.prepare graph measured := by
  refine .input ?_ (.frame pack)
  with_unfolding_all repeat' constructor

theorem test (L : ℕ) : Typed (Adaptive.test L) measured (.pair saved .bit) := by
  with_unfolding_all repeat' constructor

theorem finish {fs : Adaptive.Checks} {p : GraphicCode}
    (h : Typed (Shortcut.compile fs p) graph bits) :
    Typed (Adaptive.finish fs p) saved bits :=
  .pipe (restore h) out

/-- Both outcomes of the volume test use the same saved graph. -/
theorem adaptive (L : ℕ) {p : GraphicCode} (h : Typed p graph bits) :
    Typed (Adaptive.algorithm L p) graph bits := by
  refine .pipe prepare (.pipe (test L) (.branch ?_ (.input .fst (finish (allTests h)))
    (.input .fst (finish (Stops.compile L h)))))
  with_unfolding_all repeat' constructor


variable {n m : ℕ}

/-- A hit fixes the output and every event, including for the typed
fallback. This statement has no restriction on the number of labels. -/
theorem compact_hit (L : ℕ) (H : Instance (Fin n) (Fin m)) (p : GraphicCode)
    {z : Log Shortcut.Answer} (hit : Compact.probe L (GMP.encode H) = (.inl z.1,z.2)) :
    (Compact.algorithm L p).eval (GMP.encode H) = z ∧
      H.Maximum (GMP.decode m z.1) := by
  have cert := Compact.certificate L H (z := z) hit
  exact ⟨(Code.executes_iff ..).mp (Compact.hit (z := z) hit p),cert.2.2.1⟩

theorem adaptive_hit (L : ℕ) (H : Instance (Fin n) (Fin m)) (p : GraphicCode)
    {z : Log Shortcut.Answer} (hit : Adaptive.probe L (GMP.encode H) = (.inl z.1,z.2)) :
    (Adaptive.algorithm L p).eval (GMP.encode H) = z ∧
      H.Maximum (GMP.decode m z.1) := by
  have cert := Adaptive.certificate L H (z := z) hit
  exact ⟨(Code.executes_iff ..).mp (Adaptive.hit (z := z) hit p),cert.2.2.1⟩

private theorem retained_le (H : Instance (Fin n) (Fin m)) : H.retained.card ≤ m := by
  simpa only [Fintype.card_fin] using Finset.card_le_univ H.retained

/-- A sufficient condition independent of the endpoint values. -/
theorem compact_correct (L : ℕ) (p : GraphicCode) (small : m ≤ L)
    (H : Instance (Fin n) (Fin m)) :
    H.Maximum (GMP.decode m ((Compact.algorithm L p).eval (GMP.encode H)).1) := by
  have ready := Compact.ready_small L H ((retained_le H).trans small)
  obtain ⟨z,hit⟩ := Compact.returns L H ready
  obtain ⟨eq,best⟩ := compact_hit L H p (z := z) hit
  rw [eq]
  exact best

/-- A sufficient volume condition independent of the endpoint values. -/
theorem adaptive_correct (L : ℕ) (p : GraphicCode) (admit : 4^(m-L) ≤ n+m+1)
    (H : Instance (Fin n) (Fin m)) :
    H.Maximum (GMP.decode m ((Adaptive.algorithm L p).eval (GMP.encode H)).1) := by
  have ok : Adaptive.allowed H L = true := by
    apply decide_eq_true
    exact (Nat.pow_le_pow_right (by decide : 0 < 4)
      (Nat.sub_le_sub_right (retained_le H) L)).trans admit
  obtain ⟨z,hit⟩ := Adaptive.returns L H ok
  obtain ⟨eq,best⟩ := adaptive_hit L H p (z := z) hit
  rw [eq]
  exact best

end GMP.Execution.Ownership.Wrappers
