import NR15.Tier.XgLeg
import NR15.Tier.WvCover
import NR15.Tier.XnHeights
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


theorem ContainedBelow.trans (a : ContainedBelow u m u' m' i h)
    (b : ContainedBelow u' m' u'' t i l) (p : cap ≤ h) (q : cap ≤ l) :
    ContainedBelow u m u'' t i cap := by
  intro k e x r f
  obtain ⟨j,v,g,y⟩ := a k e x (r.trans_le p) f
  obtain ⟨o,w,z,d⟩ := b j v x (r.trans_le q) g
  exact ⟨o,w,z,y.zone.trans d.zone,y.top.trans d.top,y.start.trans d.start,y.col.trans d.col⟩

structure Anchor (u : Route F n Y) (z : Route F n Y') (c : Fin n → Bool)
    (o t : ℕ) (π init : Fin n → ℤ) : Prop extends Synchronous u z c o t π init where
  blank : z.basis 0 = LinearMap.id
  map : ∃ G, Carries (u.price o) (z.price t) G ∧ Pulls G (z.basis t) (u.basis o)

structure Snapshot (u : Route F n Y) (z : Route F n Y') (y : Route F n Y'') (c : Fin n → Bool)
    (o t l m : ℕ) (π init : Fin n → ℤ) (d : ℤ) : Prop extends Anchor u z c o t π init where
  retain : ∀ i, Quiet (u.owner l) π init i → ∀ h, h ≤ z.tall t i → h + d ≤ u.tall l i →
    ContainedBelow z t y m i h
  fee : ∀ i, Quiet (u.owner l) π init i → d < u.tall l i → z.price 0 i = y.price 0 i

theorem Snapshot.earlier {Y₁ : Type} {w₁ : Route F n Y₁}
    (a : Snapshot u u' u'' color k t k m π init h)
    (e : Anchor u w₁ color o l' π init) (b : o ≤ k)
    (p : ∀ i, Quiet (u.owner k) π init i → ContainedBelow w₁ l' u' t i (w₁.tall l' i)) :
    Snapshot u w₁ u'' color o l' k m π init h := by
  refine ⟨e,?_,?_⟩
  · intro i r x g v
    have l₀ := e.size i (r.down a.old b)
    have l₁ := a.size i r
    have z : u.tall o i ≤ u.tall k i := tall_increasing _ _ b
    exact (p i r).trans (a.retain i r x (by omega) v) g le_rfl
  intro i r d
  exact (e.leaf i (r.down a.old b)).symm.trans ((a.leaf i r).trans (a.fee _ r d))

theorem Snapshot.pattern (a : Snapshot u u' u'' color k t k m π init h)
    (p : Quiet (u.owner k) π init i) (q : h ≤ u.tall k i - l) (e : 0 ≤ h) :
    Pattern u k u'' m i color l := by
  have x := a.size i p
  exact (a.below _ p).transport (a.retain i p l (by omega) (by omega)) (by omega)

end NR15.Radius
