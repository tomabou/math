import NR15.Shoal.Cabinet
import NR15.Mast.Layer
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

open NR15.Ridge NR53.Wedge.Spin.Fold NR53.Branched.Reduce

def Thick (a : Deck F n) := ∀ i d, d < high a i → ¬ Tiny (zone a d i)

theorem through {a b : Deck F n} {δ : Fin n → ℕ}
    (r : Bump a b δ) (v : Ridge.Aligned b) (t : Thick b) : Thick a := by
  intro i d m
  rw [← r.region v m.le]
  exact t _ _ (by rw [r.height]; omega)

theorem step {a a₁ : Bank.Old F n} {g : Bank.Page}
    (q : Meter.Step X a a₁ g i) (w : Thick (Meter.system a)) : Thick (Meter.system a₁) := by
  obtain ⟨r,f,e,_⟩ := q.slot.actual
  obtain ⟨_,k,_⟩ := q.state.pass f e
  exact through (Meter.Old.bump f (Meter.aligned k)) q.state.type w

theorem train {a a₀ : Bank.Old F n} {S E : Set (Fin n)} {g : Mem Bank.Page}
    (q : Pursuit.Train X S g d a a₀ i E k t) (w : Thick (Meter.system a)) :
    Thick (Meter.system a₀) := by
  induction q with
  | one _ _ h _ => exact step h w
  | more _ _ h _ ih => exact ih (step h w)

theorem route {a a₀ : Bank.Old F n} {g : Mem Chain.Strip}
    (q : Descent.Route X g d a a₀ k t) (w : Thick (Meter.system a)) :
    Thick (Meter.system a₀) := by
  induction q with
  | nil => exact w
  | cons f _ ih =>
    obtain ⟨_,_,_,v,_⟩ := f.data
    exact ih (train v w)


end NR15.Shoal
