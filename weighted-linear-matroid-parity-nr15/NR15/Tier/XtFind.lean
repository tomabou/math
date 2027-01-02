import NR15.Tier.XsGrowth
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


structure Lace (u : Route F n Y) (w : Route F n Y') (color : Fin n → Bool)
    (m l : ℕ) (stops : Set ℕ) (μ : Fin n → Prop) (δ : ℤ) (k o : ℕ) :
    Prop extends EquivalentAt u w color k o where
  old : k < m
  new : o < l
  keep : Held u u stops μ δ k

local notation "L₀" => Lace r₀ w₂ color m l' stops μ δ

namespace Season
variable (ss : Season r₀ u' v₂ w₂ color m m' l' π init h G stops μ δ)
include ss

theorem right (e : k < m) (x : Held r₀ r₀ stops μ δ k) : ∃ o, L₀ k o := by
  obtain ⟨i,f,t,y,b,c⟩ := x
  have d := duration_nonneg r₀ (k+1) i
  obtain ⟨p,_,_⟩ := ss.ring y b (by omega)
  have z := Age.last ss.old e f
  obtain ⟨o,u,_,w,v⟩ := p k e _ (by omega) z
  exact ⟨o,⟨w,v⟩,e,u,i,f,t,y,b,c⟩

theorem extent (t : ℕ) (y : t ∈ stops) (b : FreeOf r₀ μ t i) (e : k < m) (g : o < l')
    (u : EquivalentAt r₀ w₂ color k o) (w : i ∈ r₀.zone k)
    (r : r₀.tall (k+1) i + δ < r₀.tall t i ∨ w₂.tall (o+1) i + δ < r₀.tall t i) :
    r₀.tall k i = w₂.tall o i ∧ r₀.tall (k+1) i = w₂.tall (o+1) i := by
  have h₀ := duration_nonneg r₀ (k+1) i
  have h₁ := duration_nonneg w₂ (o+1) i
  obtain ⟨p,_,_⟩ := ss.ring y b (by omega)
  have z : r₀.tall t i ≤ r₀.tall m i := tall_increasing _ _ (ss.ok _ y)
  have d := ss.nonneg.trans ss.slack
  exact u.full p ss.old ss.coat.final ss.short ss.coat.concise (by omega) e g w (by omega)

theorem left (g : o < l') (x : Held r₀ w₂ stops μ δ o) : ∃ k, L₀ k o := by
  obtain ⟨i,f,t,y,b,c⟩ := x
  have d := duration_nonneg w₂ (o+1) i
  obtain ⟨p,_,_⟩ := ss.ring y b (by omega)
  have z := Age.first ss.coat.final g f
  have z₁ : r₀.tall t i ≤ r₀.tall m i := tall_increasing _ _ (ss.ok _ y)
  have w := ss.nonneg.trans ss.slack
  have v := z.stop
  obtain ⟨k,e,s⟩ := Age.exists z.nonneg (show w₂.tall o i < r₀.tall m i by omega)
  obtain ⟨o₀,_,p₁,q,r⟩ := p k e _ (by omega) s
  have h := p₁.unique z
  subst o₀
  have l : EquivalentAt r₀ w₂ color k o := ⟨q,r⟩
  have j := (ss.extent t y b e g l s.live (.inr c)).2
  exact ⟨k,l,e,g,i,s.live,t,y,b,by omega⟩

end Season

end NR15.Radius
