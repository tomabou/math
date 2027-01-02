import NR15.Shoal.Desk
import NR15.Mast.Read
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shoal

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Forest NR53.Repair.Actual.Middle NR53.Branched
open NR53.Branched.Rescan.Renew
open NR53.Wedge NR53.Wedge.Spin NR53.Phase NR53.Substitute.Pool
open NR15.Slope NR15.Meter NR15.Descent Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r p h d o k j₀ t b H N R W : ℕ}
  {A : Mat F r p} {c w : Fin p → ℤ} {J : Selection p} {S : Selection r} {L : Prices r h}
  {τ ν : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {v : Addr} {l : Ordinary.Answer} {z : Cabinet F} {x : Tableau F}
  {old newer m : Mem Bool} {labels : Mem ℕ} {y : Panel F} {u : Bank.Old F n}
  {K C D G : Matrix (Fin n) (Fin n) F} {M B : (Fin n → F) →ₗ[F] (Fin n → F)}
  {i j : Fin n} {P : Mouth.Scale} {s : Raise.Batch F} {X : Meter.Source F n}
variable [NeZero n]

open NR53.Wedge.Spin.Fold NR53.Branched.Reduce.Peel NR15.Mast

theorem trim {κ : Replace.Packet F} {xs : List (Slip F (Fin n))}
    (p₀ : Plain xs) (h : Reduce.Stack n κ xs) (τ : Reprice.Task (Ordinary.Name p S) n)
    (x : Tableau F) :
    changeOf τ x κ = 1 ∧ leafValues n (removed n x κ).1 = leafValues n x := by
  have g : Partners (Gauge.peer τ) (twos (Spin.Fold.fold xs)) := by
    rw [p₀.compact.empty];simp [Partners]
  have t := Reduce.Peel.gather (π:=leafValues n x) (Reduce.stack h.2 h.1) g
    (p₀:=x.2) (fun _ => rfl)
  have e : changeOf τ x κ = _ := Gauge.read_mix t.2.1
  rw [p₀.compact.empty] at e
  refine ⟨e.trans (Gauge.byPair_id _),?_⟩
  ext i
  refine (t.2.2 i).trans ?_
  simp [posted,p₀.compact.empty,changeBy]



end NR15.Shoal
