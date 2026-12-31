import Rank2.Jet.Twin
import Rank2.Internal.Counters

/-! After the two leading coefficients have been found, compare
their orders with the requested orders on the index wires. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Sweep
open Matrix Transfer Pencil Reach Run Polynomial Code Finset History Large Large.Flow
open Internal (Cost Mid)
variable {m k h : ℕ} {K : Type} [Field K] [DecidableEq K]
  {x y : Fin m → K} {B : Mid m K} {i j : Fin m} {g : Gauge K} {l : Log m K}
  {S U : Area m} {θ φ : Line m → Bool} {W : Wire} {N p q : ℕ}


def order (p : ℕ) : Peak → Code W Flag
  | none => .flag false
  | some (q,_) => Internal.Frag.both (.le (.number p) (.number q))
      (.le (.number q) (.number p))

theorem order_ok (g : Gauge K) (x : W K) (p : ℕ) (c : Peak) :
    Cost g (order p c) x (atOrder p c) 8 0 := by
  rcases c with _|⟨q,β⟩
  · exact (Cost.flag _ _ false).weaken (by decide) le_rfl
  have hp := Cost.number g x p
  have hq := Cost.number g x q
  exact ((hp.le hq).both (hq.le hp)).flag _ (by rw [atOrder,decide_eq_true_eq,le_antisymm_iff])

def onTime (p q : ℕ) (c : Peak × Peak) : Code W Flag :=
  Internal.Frag.both (order p c.1) (order q c.2)

theorem onTime_ok (g : Gauge K) (x : W K) (p q : ℕ) (c : Peak × Peak) :
    Cost g (onTime p q c) x (atOrder p c.1 && atOrder q c.2) 18 0 :=
  (order_ok g x p c.1).conjunction (order_ok g x q c.2)

end Rank2.Local.Sweep
