import NR15.Flag.ScriptBook

/-! Chronological correctness follows from the pointwise equation
on legal probes. No order or arithmetic is demanded on other rows. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Script
open NR53 NR15.Run NR15.Root.Flag Numerical Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w r : ℕ}
    {δ : ℝ} {ι : Type*} {T : ι → ℝ}
    {G H : Mem F}
variable {X : Trial F} {A : Track F} {v : Static.Answers F}

variable (u : Blends X)

include u

theorem action (h : t < X.1.1) :
    Static.Follows (ideal X) false t (exactAt X t) (exactAt X (t+1)) := by
  intro j r i a
  change exactAt X t (X.2.1.2 j) i + (if Static.live (ideal X) i t then
    Static.signed false (Static.step (ideal X) t i (X.2.1.2 j)) else 0) =
    exactAt X (t+1) (X.2.1.2 j) i
  change Static.live (ideal X) i t at a
  rw [ite_eq_left a,step h]
  exact ((u _ h _ r) _ (fun _ _ => rfl)).1 _ ((active h).mp a)

theorem reply (h : t < X.1.1) :
    Static.stageOK (ideal X) (actions X.1 t) false t (exactAt X t) (exactAt X (t+1)) := by
  rw [act h]
  intro j r M
  let k := X.2.1.2 j
  change (∀ i, ¬Static.live (ideal X) i t → M i = exactAt X t k i) → _
  intro d
  have y := u _ h _ r
  have e : ∀ i, ¬marked (X.1.2 t) i → M i = exactAt X t k i :=
    fun i p => d _ (mt (active h).mp p)
  constructor
  · intro i b
    change (Static.choice (book X) t i).2 * wire (X.1.2 t) M (Static.choice (book X) t i).1 =
      Static.step (ideal X) t i k
    rw [assigned h,step h]
    exact y.agree _ e ((active h).mp b)
  intro i
  change Query.run (cmds (X.1.2 t)) M i =
    if Static.live (ideal X) i t then M i else exactAt X (t+1) k i
  simp only [active h]
  exact (y M e).2 i

theorem drives : Static.Drives Static.answer (plan X) (ideal X) (exactAt X) :=
  Static.drives ⟨Static.responses (book X),rfl⟩ rfl (fun _ => action u) (fun _ => reply u)

theorem correct (C : Static.Census (book X)) (h : j < X.2.1.1) :
    run X (X.2.1.2 j) = history X.1 (X.2.2 (X.2.1.2 j)) X.1.1 :=
  (drives u).correct (C.filled _) h

end NR15.Flag.Script
