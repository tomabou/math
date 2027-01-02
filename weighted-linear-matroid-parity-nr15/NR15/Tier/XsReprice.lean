import NR15.Tier.WvLaw
import NR15.Tier.XrCoating
import NR15.Tier.XlBasis
import NR15.Tier.XlPrice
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


/-- A checkpoint ending the original constant-pivot run is sufficient for testing
the tie. The retained time interval may extend into later quiet runs. -/
theorem Snapshot.evidence (a : Snapshot u u' u'' color (k+b) m t m' π init h)
    (d : Coating u'' v₂ w₂ color m' l' G)
    (r : RunsTo u color t) (c : Concise u color t)
    (p : Segment u color k b s) (e : k+b ≤ t) (g : ℓ < l')
    (w : MeetsEnd u v₂ color k ℓ)
    (y : ∀ i ∈ u.zone k, Quiet (u.owner t) π init i)
    (x : ∀ i ∈ u.zone k, u.tall (k+1) i + h < u.tall t i)
    (f : ∀ i ∈ u.zone k, FirmAt u'' m' i) :
    Evidence u w₂ color k ℓ := by
  have h₀ : k < k+b := Nat.lt_add_of_pos_right p.positive
  have b₀ := (a.old _ h₀).held
  have c₀ : Concise u color (k+b) :=
    fun _ i _ j => c _ (i.trans_le e) _ (j.trans_le e)
  obtain ⟨l₁,d₁,v⟩ := a.endpoint c₀ h₀ b₀ ((y _ b₀).down r e)
  have echoes (i) (j : i ∈ v₂.zone ℓ) : Echo u'' m' v₂ l' i :=
    d.full i (f i (w.zone.symm ▸ j))
  obtain ⟨k',g',_,z,q⟩ := original_cut echoes d.short d.raw d.trim g
  have closed : Sealed u' (l₁+1) (u.zone k) := by
    rw [v.zone]
    exact closed_after a.new d₁
  have height (i) (j : i ∈ u.zone k) : u'.tall (l₁+1) i = u''.tall (k'+1) i :=
    (v.height i j).symm.trans ((w.height i j).trans (z _ (w.zone ▸ j)).symm)
  have hold (i) (j : i ∈ u.zone k) :
      ContainedBelow u' m u'' m' i (u'.tall (l₁+1) i) := by
    apply a.retain _ (y _ j) _ (tall_increasing _ _ d₁)
    change u'.tall (l₁+1) i + h ≤ _
    rw [← v.height _ j]
    exact (x i j).le
  have fit : Fit u' u'' m m' (l₁+1) (k'+1) (u.zone k) :=
    ⟨d₁,g',closed,height,hold⟩
  obtain ⟨D,a₀,a₁⟩ := a.map
  obtain ⟨K,u₀⟩ := d.bid _ g
  refine ⟨_,_,p,reprice p a.new a.blank d₁ a₀ a₁ closed ?_ ?_ u₀ ?_⟩
  · intro i j
    have j₁ : i ∈ v₂.zone ℓ := w.zone ▸ j
    have h₁ := duration_nonneg u (k+1) i
    have h₂ := x i j
    have fees := a.fee i (y _ j) (by omega)
    exact (price_below a.new d.raw d₁ g' (height _ j) fees (hold _ j)).trans
      (price_echo d.raw d.trim g' g (z _ j₁) (d.fee _ (f _ j)) (echoes _ j₁))
  · intro z₁ i j
    exact (fit.equals a.new d.raw a.blank d.blank i j).trans (d.basis _ _ g q _ _ (w.zone ▸ j))
  intro i j
  rw [crown,crown,← v.height _ j,a.size _ ((y _ j).down r e)]

end NR15.Radius
