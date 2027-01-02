import NR15.Tier.XtLace
import NR15.Tier.WxEvidence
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


theorem along (u : L₀ a₁ b₁) (v : L₀ k o) (f : a₁ < k)
    (w : i ∈ w₂.zone b₁) (g : i ∈ w₂.zone o) : b₁ < o := by
  have x := (ss.below u (u.zone.symm ▸ w)).2
  have y := (ss.below v (v.zone.symm ▸ g)).1
  have p : r₀.tall (a₁+1) i ≤ r₀.tall k i := tall_increasing _ _ f
  by_contra! z
  have q : w₂.tall o i ≤ w₂.tall b₁ i := tall_increasing _ _ z
  have h := (Age.first ss.coat.final u.new w).stop
  omega

theorem back (u : L₀ a₁ b₁) (v : L₀ k o) (f : b₁ < o)
    (w : i ∈ w₂.zone b₁) (g : i ∈ w₂.zone o) : a₁ < k := by
  have b : i ∈ r₀.zone a₁ := u.zone.symm ▸ w
  have x := (ss.below u b).2
  have y := (ss.below v (v.zone.symm ▸ g)).1
  have p : w₂.tall (b₁+1) i ≤ w₂.tall o i := tall_increasing _ _ f
  by_contra! z
  have q : r₀.tall k i ≤ r₀.tall a₁ i := tall_increasing _ _ z
  have h := (Age.first ss.old u.old b).stop
  omega

theorem single : Single L₀ := by
  intro k b c p q
  exact ss.coat.concise _ p.new _ q.new (p.zone.symm.trans q.zone) (p.bit.symm.trans q.bit)

theorem braid (b : Canopy.Seq r₀.zone 0 m) (c : Canopy.Seq w₂.zone 0 l') :
    Braid r₀.zone w₂.zone m l' (Function.Embedding.refl (Fin n)) L₀ := by
  refine ⟨b,c,fun _ _ x => ⟨x.old,x.new⟩,?_,?_,?_,?_,?_⟩
  · intro k o x
    rw [x.zone]
    exact (Set.image_id _).symm
  · intro k o x i h z d g
    change i ∈ r₀.zone z at g
    obtain ⟨t,y,q,j⟩ := ss.held x.old x.keep (x.zone.symm ▸ h)
    have f : r₀.tall (z+1) i ≤ r₀.tall (k+1) i := tall_increasing _ _ (Nat.succ_le_succ d.le)
    obtain ⟨l,u⟩ := ss.right (d.trans x.old) ⟨i,g,t,y,q,by omega⟩
    exact ⟨l,ss.along u x d (u.zone ▸ g) h,u⟩
  · intro k o x i h z d g
    obtain ⟨t,y,q,j⟩ := ss.above x (x.zone.symm ▸ h)
    have f : w₂.tall (z+1) i ≤ w₂.tall (o+1) i := tall_increasing _ _ (Nat.succ_le_succ d.le)
    obtain ⟨l,u⟩ := ss.left (d.trans x.new) ⟨i,g,t,y,q,by omega⟩
    exact ⟨l,ss.back u x d g h,u⟩
  · exact fun _ _ _ _ p q f _ => ss.along p q f
  exact fun _ _ _ _ _ _ _ p => p

end Season
end NR15.Radius
