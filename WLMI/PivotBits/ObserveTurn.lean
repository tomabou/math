import WLMI.PivotBits.ObserveSpine
import WLMI.Delay.SpineBill

/-! # The elapsed time bounds the number of delayed pivots in all rounds -/
noncomputable section
namespace WLMI.PivotBits.Near
open WLMI.Model WLMI.LV WLMI.Delay
variable {K X : Type} [Field K] [DecidableEq K] {r n h k l N a b : ℕ}

theorem iterate {c : X → Bool} (test : Build K c b) (f : Jet K X X)
    (extract : X → Store K r n k l)
    (hs : ∀ x v, Advance (extract x) (extract (f.run x v).1) (f.run x v).2)
    (m : ℕ) (x : X) :
    ∀ v : (Jet.iterate test f m).Space, let y := (Jet.iterate test f m).run x v
      Advance (extract x) (extract y.1) y.2 := by
  induction m generalizing x with
  | zero => intro v; exact Advance.refl _ _
  | succ m ih =>
    rw [Jet.iterate]
    rintro ⟨u,v,w⟩
    cases hc : c x with
    | true =>
      simp only [Jet.branch,Jet.run,Cmd.run,addCost,(test.spec x).1,hc,ite_true]
      exact Advance.refl _ _
    | false =>
      have hr := (hs x v).trans (ih (f.run x v).1 w)
      simp only [Jet.branch,Jet.run,Jet.link,Cmd.run,addCost,(test.spec x).1,hc,
        Bool.false_eq_true,ite_false]
      exact hr.mono (by unfold Jet.run; omega)

end WLMI.PivotBits.Near
