import NR15.Tier.XtFind
import NR15.Tier.XsReprice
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

local notation "L₀" => Lace r₀ w₂ color m l' stops μ δ
variable {b₁ a₁ : ℕ}

namespace Season
variable (ss : Season r₀ u' v₂ w₂ color m m' l' π init h G stops μ δ)
include ss


theorem below (w : L₀ k o) (g : i ∈ r₀.zone k) :
    r₀.tall k i = w₂.tall o i ∧ r₀.tall (k+1) i = w₂.tall (o+1) i := by
  obtain ⟨t,y,b,c⟩ := ss.held w.old w.keep g
  exact ss.extent t y b w.old w.new w.toEquivalentAt g (.inl c)

theorem above (w : L₀ k o) (g : i ∈ r₀.zone k) :
    ∃ t ∈ stops, FreeOf r₀ μ t i ∧ w₂.tall (o+1) i + δ < r₀.tall t i := by
  rw [← (ss.below w g).2]
  exact ss.held w.old w.keep g

theorem prices (w : L₀ k o) (g : i ∈ r₀.zone k) :
    r₀.price 0 i = w₂.price 0 i ∧ ∀ j, G i j = (1 : Matrix (Fin n) (Fin n) F) i j := by
  obtain ⟨t,y,b,c⟩ := ss.held w.old w.keep g
  have := duration_nonneg r₀ (k+1) i
  obtain ⟨_,e,v⟩ := ss.ring y b (by omega)
  exact ⟨v,ss.coat.pair _ e⟩

theorem evidence (w : L₀ k o) : Evidence r₀ w₂ color k o := by
  obtain ⟨i,f,t,y,b,c⟩ := w.keep
  obtain ⟨d,s,p,e,z,l,r⟩ := ss.step _ y _ (ss.under y w.old c)
  have meet : MeetsEnd r₀ v₂ color k o := by
    refine ⟨⟨w.zone.trans (ss.coat.generated.zone _ w.new).symm,
      w.bit.trans (ss.coat.generated.bit _ w.new).symm⟩,?_⟩
    intro j h
    exact (ss.below w h).2.trans (ss.coat.generated.height w.new).symm
  have z₀ := ss.ok t y
  have q : RunsTo r₀ color t := fun _ u => ss.old _ (u.trans_le z₀)
  have h₀ : Concise r₀ color t := fun _ u _ g => ss.short _ (u.trans_le z₀) _ (g.trans_le z₀)
  refine r.evidence ss.coat q h₀ p e w.new meet ?_ ?_ ?_
  · intro j g
    exact ss.quiet (ss.same y w.old f b c g).1
  · intro j g
    have := ss.slack
    have := (ss.same y w.old f b c g).2
    omega
  intro j g
  obtain ⟨j₀,j₁⟩ := ss.same y w.old f b c g
  have := duration_nonneg r₀ (k+1) j
  exact (ss.ring y j₀ (by omega)).2.1

theorem dur (w : L₀ k o) : r₀.dur k = w₂.dur o := by
  have g := (ss.old _ w.old).held
  obtain ⟨v,u⟩ := ss.below w g
  rw [r₀.tall_next,w₂.tall_next,ite_eq_left g,ite_eq_left (w.zone ▸ g)] at u
  omega

end Season
end NR15.Radius
