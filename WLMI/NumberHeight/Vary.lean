import WLMI.NumberHeight.Protection
import WLMI.ColorHeight.Vary

/-! # Slot substitution preserves the arithmetic operand estimates -/
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
namespace WLMI.NumberHeight
open Height PivotBits Design WeightBits
open ThreadBits (Poly)
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {N a b i j k m : ℕ}
  {X Y Z : Ty} {s : Fin N → K} {w : Design.Name → ℕ} {h : 0 < N}
  {p : Expr X Y} {q : Expr Y Z}
open scoped Classical
open Design.Expr

theorem Inspect.vary (a : Design.Name) (u : ℕ) {x : X.val K N}
    (hx : Inspect g h s (Function.update w a u) b p x) :
    Inspect g h s w b (p.vary a) (u,x) := by
  induction p with
  | localGate | size | alphabet => exact hx
  | atom o => exact ⟨trivial,hx⟩
  | slot z =>
    rw [Expr.vary]
    split <;> trivial
  | seq v r iv ir =>
    rw [Inspect] at hx
    rw [Expr.vary,Inspect,Inspect,Expr.eval,vary_eval]
    exact ⟨⟨trivial,iv hx.1⟩,ir hx.2⟩
  | pair v r iv ir | read v r iv ir =>
    rw [Inspect] at hx
    rw [Expr.vary,Inspect]
    exact ⟨iv hx.1,ir hx.2⟩
  | ite c v r ic iv ir =>
    rw [Inspect] at hx
    rw [Expr.vary,Inspect]
    exact ⟨ic hx.1,iv hx.2.1,ir hx.2.2⟩
  | table v iv =>
    intro t
    rw [Inspect]
    exact ⟨by simp [Inspect,CheckOp],iv (hx t)⟩
  | loop v r iv ir =>
    rw [Inspect] at hx
    rw [Expr.vary,Inspect]
    refine ⟨iv hx.1,fun t ht => ?_⟩
    simp only [Inspect,CheckOp,Expr.eval,Op.eval,true_and]
    rw [Expr.vary_eval h s w v a u x,show (fun i y => (r.vary a).eval h s w (u,x,i,y)) = (fun i y => r.eval h s (Function.update w a u) (x,i,y)) from funext fun i => funext fun y => Expr.vary_eval h s w r a u (x,i,y)]
    exact ir (hx.2 t ht)

theorem Tame.vary (u : Tame p) (a : Design.Name) : Tame (p.vary a) := by
  obtain ⟨f,hf,tf⟩ := u
  refine ⟨f,hf,?_⟩
  intro K _ _ g N i s w h e x hx
  rcases x with ⟨t,y⟩
  rw [Fits] at hx
  have e' : Limits g s (Function.update w a t) i := by
    refine ⟨e.bound,e.loss,e.seed,?_⟩
    intro z
    by_cases hz : z = a
    · subst z; rw [Function.update_self]; exact hx.1
    · rw [Function.update_of_ne hz]; exact e.slot _
  obtain ⟨u,v⟩ := tf h e' y hx.2
  rw [vary_eval]
  exact ⟨u.vary a t,v⟩

theorem _root_.WLMI.ColorHeight.Controlled.vary (u : ColorHeight.Controlled p) (a : Design.Name) :
    ColorHeight.Controlled (p.vary a) := ⟨u.real.vary a,u.tame.vary a⟩

end WLMI.NumberHeight
