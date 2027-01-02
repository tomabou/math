import NR15.Pine.Down
import NR15.Shoal.Depth
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Pine


open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR53.Repair.Actual.Middle NR53.Front NR15.Cedar
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l r d p : ℕ} [NeZero n]
  {x y : Tableau F} {i j : Fin n} {κ κ' : Replace.Packet F}
  {θ : Bool} {α β : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {μ : Fin n → Prop}


open NR15.Canopy NR53.Phys NR53.Phys.Roll NR53.Phys.Reader.Collect
variable {t u v b m : ℕ} {f g : Replace.Packet F} {a₀ : Entry F}
  {xs : List (Entry F)} {X Y : Refill.File F} {U : Set (Fin n)}
variable {a a' : Fin n → Fin n} {h h' : Fin n → Pile F}

variable {u₀ u₁ : Bank.Old F n} {src : Meter.Source F n}

theorem Archive.step {g : Bank.Page} (q : Meter.Step src u₀ u₁ g i)
    (s : Archive n f u₀.owner u₀.pile) :
    Archive n f u₁.owner u₁.pile := by
  obtain ⟨r,b,w,_⟩ := q.slot.actual
  obtain ⟨_,p,_⟩ := q.state.forest
  have z := p.fixed
  rw [b.first] at s z
  rw [b.next]
  exact s.lower z b.divided

theorem Archive.train {g : Mem Bank.Page}
    (q : Pursuit.Train src Z g d u₀ u₁ i U k t)
    (s : Archive n f u₀.owner u₀.pile) :
    Archive n f u₁.owner u₁.pile := by
  induction q with
  | one _ _ h _ => exact s.step h
  | more _ _ h _ ih => exact ih (s.step h)

theorem Archive.route {g : Mem Chain.Strip}
    (q : Descent.Route src g d u₀ u₁ k t)
    (s : Archive n f u₀.owner u₀.pile) :
    Archive n f u₁.owner u₁.pile := by
  induction q with
  | nil => exact s
  | cons f _ ih =>
    obtain ⟨_,_,_,v,_⟩ := f.data
    exact ih (s.train v)


end NR15.Pine
