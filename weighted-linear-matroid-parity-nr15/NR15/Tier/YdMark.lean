import NR15.Tier.YbProduct
import NR15.Tier.YaMerge
import NR15.Tier.XvCount
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}


variable {Y' : Type} {u' : Route F n Y'} {h l₀ l₁ : ℤ} {m₀ m₁ d₁ t : ℕ}
variable {μ : Fin n → Prop}

open NR15.Watch NR53.Branched.Rescan.Period
variable {v₁ : Route F n Y'} {w : ℤ} {j₁ : Fin n}

variable {T₀ : Finset (Fin n)} {init : Fin n → ℤ}
  {Y'' : Type} {u'' : Route F n Y''}

open NR15.Vote
variable {z₁ : Fin n → F} {l' m' : ℕ}

variable {k' t' : ℕ} {cap : ℤ}

open NR15.Coat

open NR53.Branched.Reduce.Peel Wedge.Spin.Fold
variable {w' : Route F n (Fin n)}

variable {v₂ w₂ : Route F n (Fin n)} {ℓ l₂ m₂ : ℕ}

variable {stops : Set ℕ} {δ : ℤ}

variable {r₀ : Route F n (Fin n)}
local notation "S₀" => Season r₀ u' v₂ w₂ color m m' l' π init h G stops μ δ

open NR15.Filtered
variable {A B : ℕ → Prop} {a₁ b₁ : ℕ} {R : ℕ → ℕ → Prop}


theorem Held.clean (q : RunsTo u color m)
    (p : ∀ t ∈ stops, t ≤ m) (d : 0 ≤ δ) (r : Held u u stops μ δ k) :
    ¬ activeMark u μ k := by
  obtain ⟨i,e,t,h,b,c⟩ := r
  have g : k < t := by
    by_contra! v
    have s : u.tall t i ≤ u.tall (k+1) i := tall_increasing _ _ (by omega)
    omega
  rintro ⟨j,w,x⟩
  exact b _ (join_after q g (p _ h) (((q _ (g.trans_le (p _ h))).join _ _).mpr (.inr ⟨e,w⟩))) x

theorem CoupledSteps.clean (f : CoupledSteps u u' m m' (Held u u stops μ δ)
      (Held u u' stops μ δ) G R)
    (q : RunsTo u color m) (p : ∀ t ∈ stops, t ≤ m) (d : 0 ≤ δ)
    (e : k < m') (h : Held u u' stops μ δ k) : ¬ activeMark u' μ k := by
  obtain ⟨o,x⟩ := (f.new _ e).mp h
  have w := (f.old _ (f.pairs.valid x).1).mpr ⟨_,x⟩
  rintro ⟨j,a,b⟩
  exact w.clean q p d ⟨j,(f.pairs.mem x).mpr a,b⟩

def looseRow (u : Route F n Y) (v : Route F n Y') (stops : Set ℕ)
    (μ : Fin n → Prop) (δ : ℤ) (k : ℕ) :=
  ¬ Held u v stops μ δ k ∧ ¬ activeMark v μ k

def looseMatrix (u : Route F n Y) (v : Route F n Y') (m : ℕ) (stops : Set ℕ)
    (μ : Fin n → Prop) (δ : ℤ) :=
  chain (shearAt v) (looseRow u v stops μ δ) m

def chargedMatrix (u : Route F n Y) (m : ℕ) (μ : Fin n → Prop) :=
  chain (shearAt u) (activeMark u μ) m

theorem partition_marks (q : RunsTo u' color m') (u : Route F n Y)
    (f : ∀ k < m', Held u u' stops μ δ k → ¬ activeMark u' μ k) :
    chain (shearAt u') (fun k => ¬ Held u u' stops μ δ k) m' =
      looseMatrix u u' m' stops μ δ * chargedMatrix u' m' μ := by
  apply Filtered.partition (shearAt u') (fun k => ¬ Held u u' stops μ δ k) (activeMark u' μ)
    _ (fun _ e y z => f _ e z y)
  intro k e _ p j v h
  apply shear_commute (q _ e) (q _ (v.trans e))
  intro i b x
  obtain ⟨o,t,y⟩ := h
  exact p ⟨o,nested_zone q v.le e x b t,y⟩

end NR15.Radius
