import NR15.Tier.XqFrame
import NR15.Tier.XiForm
import NR15.Canopy.Domains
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



theorem nested_zone (q : RunsTo u color m) (b : k ≤ o) (e : o < m)
    (f : i ∈ u.zone k) (g : i ∈ u.zone o) :
    u.zone k ⊆ u.zone o := by
  rcases b.eq_or_lt with rfl|b
  · exact Set.Subset.rfl
  intro j r
  have t := ((q _ (b.trans e)).join i j).mpr (.inr ⟨f,r⟩)
  exact (q _ e).closed i j (join_after q b e.le t) g

def FirmAt (u : Route F n Y) (m : ℕ) (i : Fin n) :=
  ∀ k < m, i ∈ u.zone k → ¬Tiny (u.zone k)

structure Coating (u : Route F n Y) (v : Route F n Y') (w : Route F n Y'')
    (color : Fin n → Bool) (m l : ℕ) (G : Matrix (Fin n) (Fin n) F) : Prop where
  raw : RunsTo u color m
  trim : RunsTo v color l
  final : RunsTo w color l
  short : Concise v color l
  generated : Matches v w color l
  bid : ∀ k ≤ l, ∃ D, Retie.Between color (v.price k) (w.price k) (v.basis k) (w.basis k) D
  leaf : v.price 0 = w.price 0
  blank : u.basis 0 = LinearMap.id
  full : ∀ i, FirmAt u m i → Echo u m v l i
  fee : ∀ i, FirmAt u m i → u.price 0 i = v.price 0 i
  basis : ∀ k t, t < l → Reading u (catalog v (t+1)) (v.zone t) m k →
    ∀ z i, i ∈ v.zone t → u.basis k z i = v.basis (t+1) z i
  pair : ∀ i, FirmAt u m i → ∀ j, G i j = (1 : Matrix (Fin n) (Fin n) F) i j

theorem Coating.concise (u₀ : Coating u u' u'' color m m' G) :
    Concise u'' color m' := by
  intro k b o c h f
  apply u₀.short k b o c
  · rw [u₀.generated.zone k b,u₀.generated.zone o c,h]
  rw [u₀.generated.bit k b,u₀.generated.bit o c,f]

theorem Coating.thick (u₀ : Coating u u' u'' color m m' G)
    (x : Pattern w' t u m i color cap) (h : 0 < cap)
    (v₀ : FirmAt w' t i) (d : 0 < w'.tall t i) :
    FirmAt u m i := by
  obtain ⟨k,b,a⟩ := Age.exists le_rfl d
  obtain ⟨o,e,w,y,_⟩ := x k b _ h a
  intro l g p
  have h₀ := Age.first u₀.raw g p
  have z : o ≤ l := by
    by_contra! f
    have t₀ := h₀.stop
    have t₁ : u.tall (l+1) i ≤ u.tall o i := tall_increasing _ _ f
    have t₂ := w.start
    have t₃ := h₀.nonneg
    omega
  have r := v₀ k b a.live
  rw [y] at r
  exact fun h₁ => r (NR15.Canopy.tiny_sub (nested_zone u₀.raw z g w.live p) ⟨i,w.live⟩ h₁)

end NR15.Radius
