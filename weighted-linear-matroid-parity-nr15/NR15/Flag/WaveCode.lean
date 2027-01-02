import NR15.Flag.WaveFeed

/-! Concrete implementation of the leaf and crossing actions.
The control bit for a leaf is obtained directly from its interval. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Wave
open NR53 NR53.Phys NR53.Phys.Bands NR15.Run Finset Numerical Pale
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R n i j k l s t v w a b c : ℕ} {δ : ℝ}


theorem paid_request {x : ι → State F} (h : Budget T)
    (q : ∀ i, (pending (feeds (x i)) (lo (x i)):ℝ) ≤ T i) :
    Paid F x (request ∘ x) T := by
  have c : Fixed F (fun x : State F => pending (feeds x) (lo x)) := by circuit
  have p : Fixed F (fun x : State F × ℕ =>
      (values x.1).2 (offset (feeds x.1) (lo x.1)+x.2)) := by circuit
  have v := c.payTab (Fixed.lit 0).empty p x h q
  exact ((Paid.input.pair v).thenFixed
    (show Fixed F (fun x : State F × Grid F =>
      ((request x.1).1,(request x.1).2.1,x.2)) by
      dsimp only [request,wireIn,ask,sample,address]; circuit) h)

variable {J : Relay.Solver F}
theorem paid_work (p : 0 < δ) (J : Relay.Solver F) : Bill F (Work J δ) := by
  apply Bill.uniform
  intro I a b T h
  choose o v w z using fun i => (h i).2
  choose t u q using w
  have d : Budget T := fun i => (h i).1
  have g := (paid_request d v).seq (((paid_submit p J).paid u).mono q)
  have y : Fixed F (fun x : State F × Outlet F => conclude x.1 x.2) := by
    unfold conclude push; circuit
  exact ((Paid.input.pair g).thenFixed y d).congr (fun i => (z i).symm)

theorem paid_leaf (p : 0 < δ) (J : Relay.Solver F) : Bill F (Leaf J δ) := by
  have g : Bill F (fun x y : State F => fun t => 1 ≤ t ∧ x=y) :=
    Bill.fit id Fixed.var (fun w => ⟨w.2,w.1⟩)
  apply Bill.by_flag (fun x => decide (lo x < hi x)) (by circuit) (paid_work p J) g
  intro x y t h
  unfold Leaf at h
  split at h
  next m => exact ⟨h.1,fun _ => h,fun e => False.elim (e (by simp [m]))⟩
  next m => exact ⟨h.1,fun e => False.elim (m (of_decide_eq_true e)),fun _ => h⟩

theorem paid_cross (p : 0 < δ) : Bill F (Cross (F:=F) δ) := by
  apply Bill.uniform
  intro I a b T h
  choose V m n e using h
  have t : Budget T := fun i => floor p (m i)
  have w (u : Bool) : Fixed F (fun x : State F × State F => send x.1 (data x.2) u) := by
    cases u <;> simp only [send,Patch.scene,bank,choice,half,ite_true, Bool.false_eq_true,ite_false] <;> circuit
  have c := ((w false).paid a t).seq ((paid_sends p).paid m)
  have d := ((w true).paid a t).seq ((paid_sends p).paid n)
  have y : Fixed F (fun x : (State F × State F) × Duo (Grid F) =>
    right x.1.1 (data x.1.2) x.2) := by unfold right mid half; circuit
  exact ((Paid.input.pair (c.pair d)).thenFixed y t).congr (fun i => (e i).symm)

def Divide (J : Relay.Solver F) (δ : ℝ) (x : State F × ℕ) :=
  CDQ.Route left (Leaf J δ) (Cross δ) x.2 x.1

theorem billed (p : 0 < δ) (J : Relay.Solver F) : Bill F (Divide J δ) :=
  CDQ.bill (by unfold left mid half; circuit) (paid_leaf p J) (paid_cross p)

end NR15.Flag.Ordered.Bottom.Pass.Wave
