import NR15.Control.Ledger
import NR53.Magnitude
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Control


open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {S X Y Z : Type} 
  {g h i j m n k d : ℕ} {μ δ σ : ℝ}
open NR15.Digit
open scoped symmDiff
variable {t : Stage F} {s s' : S} {p : I → S} {u : I → Stage F}
open Cost
namespace Pilot
variable (a : Pilot F S X)


def reserve (t : Stage F) := 170000*a.scale.up t

theorem budget : Budget a.reserve := fun t => by
  unfold reserve;linarith only [a.scale.room t]

theorem log_bound (t : Stage F) : (logFactor t.rows:ℝ) ≤ a.reserve t := by
  have h : (1:ℝ) ≤ t.rows := by exact_mod_cast t.bounds.2.1
  have v : (1:ℝ) ≤ t.pairs := by exact_mod_cast t.bounds.2.2.2.1
  have x := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) (logFactor t.rows))
    (one_le_mul_of_one_le_of_one_le v h)
  unfold reserve
  linarith only [a.scale.mass t,x,a.scale.room t]

theorem fuel_cost : Paid F Stage.input fuel a.reserve := by
  have m := Fixed.var (F:=F) (X:=Input F × Phase.Carry F)
  have y := m.snd.snd.snd.fst.fst
  have r := ((m.fst.fst.fst.inc y).inc y).paid Stage.input a.budget
  have p := (r.thenFixed Fixed.var.asInt a.budget).seq
    (paid_log F (fun t : Stage F => t.rows) a.budget a.log_bound)
  have z := Fixed.var (F:=F) (X:=ℕ × ℕ)
  exact (r.pair p).thenFixed (((Fixed.num 16000).times z.fst).times z.snd) a.budget

theorem simulate :
    Paced F Stage.input (fun t => a.encode t (a.stop t)) a.reserve
      (fun t => t.limit a.limit) := by
  have z := a.openPaid.mono (U:=a.reserve) (fun t => by
    unfold reserve;linarith only [a.scale.room t])
  have p : ∀ t, a.run.ok (a.enter t) := a.start
  have m := a.run.issue p (u:=fuel) z (a.fuel_cost.paced _)
    (fun t => (a.out t).2.2.2) (fun _ => le_rfl)
  exact m.congr (fun t => by rw [reach];rfl)

theorem execute :
    Paced F Stage.input (fun t => a.encode t (a.stop t))
      (fun t => t.bill a.scale.exponent (a.scale.degree+1))
      (fun t => t.limit a.limit) := by
  apply a.simulate.grow (170000*a.scale.coeff)
  intro t;rw [reserve,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  exact mul_le_mul_of_nonneg_left (a.scale.display t) (by norm_num)

end Pilot
end NR15.Control
