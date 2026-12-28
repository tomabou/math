import GMP.Ownership.Wrappers

/-!
# Owner names at a successful exit

A successful observation lets us replace the unreachable continuation
with a well-typed one. The replacement preserves the entire annotated
receipt on every starting bank. Thus the output mask has a single live
owner even if no layout was supplied for the unused continuation.
-/

namespace GMP.Execution.Ownership.Wrappers

variable {F X Y Z : Type} [Field F] [DecidableEq F]

/-- Agreement on one actual input, without any restriction on the names. -/
def Agree (x : X) (p q : Code F X Y) : Prop := ∀ s, run p x s = run q x s

namespace Agree

variable {x : X} {p q : Code F X Y}

theorem refl : Agree x p p := fun _ => rfl

theorem pipe {u v : Code F Y Z} (first : Agree x p q)
    (next : Agree (q.eval x).1 u v) : Agree x (.pipe p u) (.pipe q v) := by
  intro s
  have h := next (run q x s).bank
  rw [← (run_good q x s).same] at h
  simp only [run,first s,follow,h]

theorem frame {z : Z × X} (body : Agree z.2 p q) :
    Agree z (.frame p) (.frame q) := by
  intro s
  simp only [run,body s.right]

theorem input {z : Z} {r : Transfer F Z X} (body : Agree (r.run z) p q) :
    Agree z (.input r p) (.input r q) := by
  intro s
  rw [run,run]
  exact body _

theorem branch {u v : Code F X Y} {b : ScalarTerm F X Bool}
    (yes : (b.eval x).1 = true → Agree x p q)
    (no : (b.eval x).1 = false → Agree x u v) :
    Agree x (.branch b p u) (.branch b q v) := by
  intro s
  cases h : (b.eval x).1
  · simp only [run,decideBranch,h,Bool.false_eq_true,ite_false,no h s]
  simp only [run,decideBranch,h,ite_true,yes h s]

end Agree

variable {x : GMP.Input} {a : Shortcut.Answer}

/-- A successful check cuts off the entire remaining list. -/
theorem same_checks {fs : List Shortcut.Check}
    (hit : (Shortcut.probe fs x).1 = .inl a) (p q : GraphicCode) :
    Agree x (Shortcut.compile fs p) (Shortcut.compile fs q) := by
  induction fs generalizing x with
  | nil => simp [Shortcut.probe] at hit
  | cons f fs ih =>
    rw [Shortcut.compile,Shortcut.compile]
    refine .pipe .refl (.branch (fun _ => .refl) (fun no => .input ?_))
    change (f.eval x).1.2 = false at no
    simp only [Shortcut.probe,no,Bool.false_eq_true,ite_false] at hit
    exact ih hit

private def middle (fs : List Shortcut.Check) (p : GraphicCode) :
    Compact.Routine Compact.Saved (Array ℕ) :=
  .branch Compact.gate Compact.zeros (.pipe
    (.frame (.pipe (Shortcut.compile fs p) Compact.convert)) Compact.lift)

private theorem unsuspend {ids : Array ℕ} {r : Log Shortcut.Outcome}
    (hit : (Compact.suspend Compact.back ids r).1 = .inl a) :
    ∃ b, r.1 = .inl b := by
  rcases r with ⟨b | y,es⟩
  · exact ⟨b,rfl⟩
  contradiction

private theorem selected {b : Log Bool} {u v : Log Compact.Result}
    (hit : (choose b (fun _ => u) (fun _ => v)).1 = .inl a) :
    (b.1 = true → u.1 = .inl a) ∧ (b.1 = false → v.1 = .inl a) := by
  constructor
  · intro h
    simpa only [choose,h,ite_true] using hit
  intro h
  simpa only [choose,h,Bool.false_eq_true,ite_false] using hit

private theorem same_middle {fs : List Shortcut.Check} {z : Compact.Saved}
    (hit : (Adaptive.inspect fs z).1 = .inl a) (p q : GraphicCode) :
    Agree z (middle fs p) (middle fs q) := by
  refine .branch (fun _ => .refl) (fun no => ?_)
  unfold Adaptive.inspect at hit
  obtain ⟨_,h⟩ := unsuspend ((selected hit).2 no)
  exact .pipe (.frame (.pipe (same_checks h p q) .refl)) .refl

theorem same_compact {L : ℕ} (hit : (Compact.probe L x).1 = .inl a)
    (p q : GraphicCode) : Agree x (Compact.algorithm L p) (Compact.algorithm L q) := by
  have inner : (Adaptive.inspect (Shortcut.tests L) (Compact.pack.eval x).1).1 = .inl a := by
    simpa only [Adaptive.inspect,Compact.probe,join] using hit
  exact .pipe (.pipe .refl (same_middle inner p q)) .refl

private def checked (L : ℕ) (p : GraphicCode) :
    Compact.Routine (Compact.Saved × Bool) (Array Bool) :=
  .branch (.value .bit (.snd .arg))
      (.input .fst (Adaptive.finish Adaptive.allTests p))
      (.input .fst (Adaptive.finish (Shortcut.tests L) p))

private theorem same_checked {L : ℕ} {z : Compact.Saved × Bool}
    (hit : (choose (pureVal z.2)
      (fun _ => Adaptive.inspect Adaptive.allTests z.1)
      (fun _ => Adaptive.inspect (Shortcut.tests L) z.1)).1 = .inl a)
    (p q : GraphicCode) : Agree z (checked L p) (checked L q) := by
  refine .branch (fun yes => ?_) (fun no => ?_)
  · exact .input (.pipe (same_middle ((selected hit).1 yes) p q) .refl)
  exact .input (.pipe (same_middle ((selected hit).2 no) p q) .refl)

theorem same_adaptive {L : ℕ} (hit : (Adaptive.probe L x).1 = .inl a)
    (p q : GraphicCode) : Agree x (Adaptive.algorithm L p) (Adaptive.algorithm L q) := by
  simp only [Adaptive.probe,join] at hit
  refine .pipe .refl (.pipe .refl ?_)
  exact same_checked (L := L) (z := ((Adaptive.test L).eval (Adaptive.prepare.eval x).1).1)
    (a := a) hit p q

open Bundle

/-- Exactly one named array is left, with no nested owners in its cells. -/
def SingleMask (z : Receipt Shortcut.Answer) : Prop :=
  ∃ i r, z.bank.owners = .header i r ∧ Blank r ∧ i < z.bank.next ∧
    ∀ j, count j z.bank.owners = if i = j then 1 else 0

private theorem single {p q : GraphicCode} (same : Agree x p q)
    (typed : Typed q Stops.graph Stops.bits) : SingleMask (run p x initial) := by
  rw [same initial]
  exact (typed.mask x.1 x.2).2

theorem checks_mask {L : ℕ} (hit : (Shortcut.probe (Shortcut.tests L) x).1 = .inl a)
    (p : GraphicCode) :
    SingleMask (run (Shortcut.compile (Shortcut.tests L) p) x initial) :=
  single (same_checks hit p _) (Stops.compile L Stops.typed_fallback)

theorem compact_mask {L : ℕ} (hit : (Compact.probe L x).1 = .inl a) (p : GraphicCode) :
    SingleMask (run (Compact.algorithm L p) x initial) :=
  single (same_compact hit p _) (compact L Stops.typed_fallback)

theorem adaptive_mask {L : ℕ} (hit : (Adaptive.probe L x).1 = .inl a) (p : GraphicCode) :
    SingleMask (run (Adaptive.algorithm L p) x initial) :=
  single (same_adaptive hit p _) (adaptive L Stops.typed_fallback)

end GMP.Execution.Ownership.Wrappers

