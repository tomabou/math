import NR15.Tier.XmEdge
import NR15.Tier.XlPrice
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


def catalog (u : Route F n Y) (m : ℕ) : Set (Phys.Bands.Stamp n) :=
  {p | ∃ k < m, p = tagAt u k}

theorem closed_after (q : RunsTo u color m) (e : k < m) :
    Sealed u (k+1) (u.zone k) := by
  intro i j w h
  rcases ((q _ e).join _ _).mp w with x|x
  · exact (q _ e).closed _ _ x h
  exact x.2

theorem stamp_injective (s : Concise u color m) (e : k < m) (g : o < m)
    (t : tagAt u k = tagAt u o) : k = o :=
  s _ e _ g (congrArg Prod.fst t) (congrArg color (congrArg Prod.snd t))

theorem catalog_iff (s : Concise u color m) (g : o < m) (e : k ≤ m) :
    tagAt u o ∈ catalog u k ↔ o < k :=
  ⟨fun ⟨b,w,v⟩ => (stamp_injective s g (w.trans_le e) v).trans_lt w,fun w => ⟨_,w,rfl⟩⟩

theorem catalog_full (s : Concise u color m) (q : RunsTo u color m) (e : k < m) :
    Coat.Reading u (catalog u (k+1)) (u.zone k) m (k+1) :=
  ⟨e,closed_after q e,fun _ g _ => catalog_iff s g e⟩

theorem repeats (y : Echo u m u' m' i) (s : Concise u' color m')
    (q : RunsTo u color m) (e : l' ≤ m') (p : k < m) (v : i ∈ u.zone k) :
    tagAt u k ∈ catalog u' l' ↔ u.tall (k+1) i ≤ u'.tall l' i := by
  have a := Age.last q p v
  obtain ⟨o,d,x,g⟩ := y.same _ p _ a
  rw [g,catalog_iff s d e]
  constructor
  · intro w
    have := x.end_height w
    omega
  intro w
  exact x.fits (by omega)

theorem preimage (t : Echo u m u' m' i) (q : RunsTo u' color m')
    (f : l' < m') (v : i ∈ u'.zone l') :
    ∃ k < m, Age u i k (u'.tall (l'+1) i - 1) ∧ tagAt u k = tagAt u' l' := by
  have a := Age.last q f v
  obtain ⟨o,d,x⟩ := Age.exists a.nonneg ((a.end_height f).trans_eq t.height.symm)
  obtain ⟨l,w,b,g⟩ := t.same o d _ x
  rw [b.unique a] at g
  exact ⟨o,d,x,g⟩

end NR15.Radius
