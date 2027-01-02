import NR15.Tier.XgPattern
import NR15.Tier.XlBefore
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


def Concise (u : Route F n Y) (color : Fin n → Bool) (m : ℕ) :=
  ∀ k < m, ∀ l < m, u.zone k = u.zone l → color (u.top k) = color (u.top l) → k = l

structure EquivalentAt (u : Route F n Y) (v : Route F n Y') (color : Fin n → Bool)
    (k l : ℕ) : Prop where
  zone : u.zone k = v.zone l
  bit : color (u.top k) = color (v.top l)

theorem Age.last (q : RunsTo u color m) (e : k < m) (a : i ∈ u.zone k) :
    Age u i k (u.tall (k+1) i - 1) := by
  have x := (Age.first q e a).stop
  exact ⟨a,by omega,by omega⟩

theorem EquivalentAt.left (x : EquivalentAt u u' color k l')
    (p : Pattern u m u' m' i color cap) (s : Concise u color m)
    (e : k < m) (h₀ : h < cap) (a : h < u.tall m i) (y : Age u' i l' h) :
    Age u i k h := by
  obtain ⟨k',b,w⟩ := Age.exists y.nonneg a
  obtain ⟨l₀,c,d,f,g⟩ := p _ b h h₀ w
  obtain rfl := y.unique d
  rw [s _ e _ b (x.zone.trans f.symm) (x.bit.trans g.symm)]
  exact w

theorem EquivalentAt.right (x : EquivalentAt u u' color k l')
    (p : Pattern u m u' m' i color cap) (s : Concise u' color m')
    (e : k < m) (d : l' < m') (h₀ : h < cap) (y : Age u i k h) :
    Age u' i l' h := by
  obtain ⟨l,c,a,f,g⟩ := p _ e h h₀ y
  rw [s _ d _ c (x.zone.symm.trans f) (x.bit.symm.trans g)]
  exact a

theorem EquivalentAt.loose (x : EquivalentAt u u' color k l')
    (p : Pattern u m u' m' i color (u.tall m i)) (s : Concise u color m)
    (e : k < m) (d : l' < m') (b : u.tall m i = u'.tall m' i)
    (y : Age u' i l' (u.tall (k+1) i - 1)) :
    u.tall (k+1) i = u'.tall (l'+1) i := by
  have := y.stop
  apply le_antisymm (by omega)
  by_contra! c
  have w : Age u' i l' (u.tall (k+1) i) := ⟨y.live,by have := y.start;omega,c⟩
  have t := (w.end_height d).trans_eq b.symm
  exact (lt_irrefl _) (x.left p s e t t w).stop

end NR15.Radius
