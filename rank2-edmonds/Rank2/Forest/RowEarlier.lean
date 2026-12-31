import Rank2.Forest.RowGroups

/-! Use the same actual register list to test the second capacity
boundary and to form the rows of the terminal-basis extension. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical


namespace Epoch

open Internal Space Meso Meso.Delay
variable {m p : ℕ} {A : Wire} {K : Type} [Field K] [DecidableEq K]
    {s : Lane m p} {e : Departure s}

namespace Meter
open BudgetCode Link

def fits (e : Departure s) (U : Finset s.origin.nodes) (b : ℕ) : Code A Flag :=
  .le (.plus (.plus (.number s.spent) (scale (support e.flight.scope) 2))
    (card U)) (.number b)

theorem fits_ok (g : Gauge K) (x : A K) (e : Departure s)
    (U : Finset s.origin.nodes) (b : ℕ) :
    Meets ((fits e U b).run (height g) x)
      (decide (s.spent+2*e.size+U.card ≤ b)) (16*width m) 0 := by
  refine (BudgetCode.le (plus (plus (numeral g x s.spent)
    (scaled (support_ok g x e.flight.scope) 2))
    (card_ok g x U (size_nodes s.origin))) (numeral g x b)).weaken ?_ le_rfl
  unfold width
  omega

def admitted (H : Draft.Shape e.flight.ledger) (b : ℕ) :
    Select A (Option (Finset s.origin.nodes)) :=
  (RowDirectory.filterMask (charge H)).bind fun U =>
    .branch (fits e U b) (.label (some U)) (.label none)

theorem admitted_ok (g : Gauge K) (x : A K) (H : Draft.Shape e.flight.ledger) (b : ℕ) :
    Selects g (admitted H b) x
      (fun U => U = if s.spent+2*e.size+(extras H).card ≤ b then some (extras H) else none)
      (price m) 0 := by
  have h := RowDirectory.filter_ok (charge_ok g x H) (size_nodes s.origin)
  refine (h.bind (v:=16*width m+1+0) (b:=0) ?_).weaken ?_ le_rfl
  · rintro _ rfl
    refine Selects.branch (b:=0) (fits_ok g x e (extras H) b) ?_
    by_cases hh : s.spent+2*e.size+(extras H).card ≤ b
    · rw [ite_eq_left (decide_eq_true hh)]
      exact Selects.label (ite_eq_left hh).symm
    rw [ite_eq_right (mt of_decide_eq_true hh)]
    exact Selects.label (ite_eq_right hh).symm
  unfold price levels width
  generalize Nat.log 2 (1+m) = k
  ring_nf
  omega

end Meter

namespace Link
variable {d n : ℕ} {q : Thin.Choice (Fin p)}

def upWith (f : Rates) (j : Design m n p) (r : Link A e d n)
    (he : s.delay+e.size ≤ j.block) (U : Finset s.origin.nodes)
    (z : Code A (Top e q)) : Flow A (Supply e q) :=
  let a : Bank A ↥U (Fin p) :=
    fun i j => Code.get r.old.baseR (s.origin.forest.inPivot i.val) j
  (f.fill j (entry e q) (Code.get (.seq z .fst)) a).retain.bind fun t =>
    .send t (.pair .snd (.seq .fst (more r f j he z t)))

theorem upWith_required (f : Rates) (j : Design m n p) (r : Link A e d n)
    (he : s.delay+e.size ≤ j.block) (H : Draft.Shape e.flight.ledger)
    (z : Code A (Top e q)) :
    upWith f j r he (extras H) z = upMore f j r he H z := rfl

end Link
end Epoch
end Rank2.Forest
