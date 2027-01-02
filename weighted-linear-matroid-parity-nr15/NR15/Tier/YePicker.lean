import NR15.Tier.YdCut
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

local notation "H₁" => Held u u stops μ δ
local notation "H₂" => Held u u' stops μ δ
local notation "S₁" => Lace u u' color m m' stops μ δ


def TestAt (u : Route F n Y) (v : Route F n Y') (stops : Set ℕ)
    (μ : Fin n → Prop) (δ : ℤ) (k : ℕ) (i : Fin n) :=
  ∃ t ∈ stops, FreeOf u μ t i ∧ v.tall (k+1) i + δ < u.tall t i

structure Boundaries (u : Route F n Y) (v : Route F n Y') (color : Fin n → Bool)
    (m l : ℕ) (G : Matrix (Fin n) (Fin n) F) (stops : Set ℕ) (μ : Fin n → Prop)
    (δ : ℤ) : Prop extends Cutoff u v color m l G stops μ δ where
  before : ∀ k < m, Held u u stops μ δ k → ∀ i ∈ u.zone k, TestAt u u stops μ δ k i
  after : ∀ k < l, Held u v stops μ δ k → ∀ i ∈ v.zone k, TestAt u v stops μ δ k i
  leaf : ∀ k < m, Held u u stops μ δ k → ∀ i ∈ u.zone k, u.price 0 i = v.price 0 i
  widths : ∀ ⦃k l'⦄, Lace u v color m l stops μ δ k l' → u.dur k = v.dur l'

theorem Season.boundaries (s : S₀) (e : Cutoff r₀ w₂ color m l' G stops μ δ) :
    Boundaries r₀ w₂ color m l' G stops μ δ := by
  refine ⟨e,fun _ h g _ => s.held h g,?_,?_,fun _ _ x => s.dur x⟩
  · intro k h g i w
    obtain ⟨_,x⟩ := s.left h g
    exact s.above x (x.zone.symm ▸ w)
  intro k h g i w
  obtain ⟨_,x⟩ := s.right h g
  exact (s.prices x w).1

end NR15.Radius
