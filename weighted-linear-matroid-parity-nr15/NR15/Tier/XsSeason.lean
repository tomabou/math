import NR15.Tier.XrCoating
import NR15.Tier.XmEndpoint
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


/-- The test is on an entire layer, and can be made at any axis of the layer. -/
def Held (u : Route F n Y) (v : Route F n Y') (stops : Set ℕ) (μ : Fin n → Prop)
    (δ : ℤ) (k : ℕ) :=
  ∃ i ∈ v.zone k, ∃ t ∈ stops, FreeOf u μ t i ∧ v.tall (k+1) i + δ < u.tall t i

structure Season (u : Route F n Y) (v : Route F n Y') (s : Route F n (Fin n))
    (w : Route F n (Fin n)) (color : Fin n → Bool) (m m' l : ℕ)
    (π init : Fin n → ℤ) (h : ℤ) (G : Matrix (Fin n) (Fin n) F) (stops : Set ℕ)
    (μ : Fin n → Prop) (δ : ℤ) : Prop where
  old : RunsTo u color m
  short : Concise u color m
  thick : ∀ i, FirmAt u m i
  coat : Coating v s w color m' l G
  nonneg : 0 ≤ h
  slack : h ≤ δ
  ok : ∀ t ∈ stops, t ≤ m
  marked : ∀ i, ¬ μ i → init i = π i
  stop : ∀ t ∈ stops, ∃ z : Route F n (Fin n), ∃ a,
    Snapshot u z v color t a t m' π init h
  step : ∀ t ∈ stops, ∀ k < t, ∃ b w, Segment u color k b w ∧ k+b ≤ t ∧
    ∃ z : Route F n (Fin n), ∃ a, Snapshot u z v color (k+b) a t m' π init h

theorem Pattern.extend (q : Pattern u t u' m' i color cap) (e : cap ≤ u.tall t i)
    (m : ℕ) : Pattern u m u' m' i color cap := by
  intro k _ h d x
  have g : k < t := by
    by_contra! y
    exact (not_lt.mpr (e.trans ((tall_increasing u i y).trans x.start))) d
  exact q k g h d x

theorem Pattern.pass (q : Pattern u m u' m' i color cap) (e : Echo u' m' u'' t i) :
    Pattern u m u'' t i color cap := by
  intro k l h d x
  obtain ⟨o,b,w,f,y⟩ := q _ l _ d x
  obtain ⟨j,r,a,g⟩ := e.same _ b _ w
  have v : u'.zone o = u''.zone j := congrArg Prod.fst g
  have p : u'.top o = u''.top j := congrArg Prod.snd g
  exact ⟨j,r,a,f.trans v,y.trans (congrArg _ p)⟩

theorem Pattern.reflect (q : Pattern u m u' m' i color cap)
    (e : Matches u' u'' color m') : Pattern u m u'' m' i color cap := by
  intro k l h d x
  obtain ⟨o,b,w,f,y⟩ := q _ l _ d x
  exact ⟨o,b,e.present b w,f.trans (e.zone _ b),y.trans (e.bit _ b)⟩

end NR15.Radius
