import NR15.Tier.WcZone
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest
open Matrix Finset Skew Wedge Phys Front Classical Branched
open Wedge.Spin Phys.Reader Wedge.Spin.Crop
open scoped symmDiff
variable {F Y : Type} [Field F] [DecidableEq F] {n r p h : ℕ}
  {A : Mat F r p} {S T : Selection r} {L : Prices r h}
  {U V : Selection p} {w : Fin p → ℤ} {a : Layout p S n}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {K J C B D G H₀ : Matrix (Fin n) (Fin n) F}
  {π P Q σ : Fin n → ℤ} {g : Fin n → Y} {W : Set (Fin n)}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {r₀ : Bool} {κ : Replace.Packet F}
  {O R : Form F (Fin n → F)} {P₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
open Retie
variable [NeZero n]
variable {X Y₀ Z₀ : Set (Fin n)} {G' K' D' C' : Matrix (Fin n) (Fin n) F}
  {E₀ E₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α' β' : Spin.Structure (Fin n)}
variable {m : ℕ} [NeZero m] {e : Fin m ↪ Fin n}
  {k₀ j₀ : Fin m} {D₀ K₀ G₀ : Matrix (Fin m) (Fin m) F}
  {Q₀ R₀ : Form F (Fin m → F)}
  {T₀ T₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {η ζ : Spin.Structure (Fin m)}
variable {V₀ : Selection p} {τ₀ : Reprice.Task (↥V₀) m}
  {π₀ P₁ Q₁ σ₀ : Fin m → ℤ} {n₀ : ℕ} {κ₀ : Replace.Packet F}
  {Y₁ : FamilyOut F (Fin m)} {x₀ : Refill.File F}
open Gauge Observed Branched.Refill Phys.Uncut Phys.Uncut.Timeline.Track
variable {x : Sparse.Input F} {y : Sparse.Stage F} {init π' : Fin n → ℤ} {c b : ℕ}
  {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}
open Phys.Reader.Collect.ByOwner
variable {op op' : Sparse.Diagonal F} {κ' : Replace.Packet F} {d k₁ k₂ l o : ℕ}
  {P' Q' σ' : Fin n → ℤ} {P₁' : FamilyOut F (Fin n)}
variable {f : ℕ → ℕ} {z : ℤ}

variable {R₀' : Fin n → ℤ} {budget : Fin n → ℤ} {cost : ℤ}
open NR15.Small.Screen.Dual.Terminal NR15.Radius


structure Quota (α : Spin.Structure (Fin n)) (budget π init : Fin n → ℤ) : Prop where
  jump : ∀ i ∈ α.zone, init i ≤ π i + 8
  count : ∀ i ∈ α.zone, ∀ S : Finset (Fin n),
    (∀ j ∈ S, j ∈ α.zone ∧ α.together i j ∧ π j ≠ init j) → 8 * (S.card:ℤ) ≤ budget i

theorem Quota.nonneg (b : Quota α budget π init) (i : Fin n) (w : i ∈ α.zone) :
    0 ≤ budget i := by
  simpa using b.count i w ∅ (by simp)

theorem Quota.take (b : Quota α budget π init) (u : β.zone ⊆ α.zone)
    (h : ∀ i j, β.together i j → α.together i j)
    (t : ∀ i ∈ β.zone, π i = π' i) : Quota β budget π' init := by
  refine ⟨fun i w => by rw [← t _ w];exact b.jump i (u w),?_⟩
  intro i w S e
  apply b.count i (u w) S
  intro j z
  obtain ⟨m,y,r⟩ := e j z
  exact ⟨u m,h _ _ y,(t _ m).symm ▸ r⟩

theorem Quota.pair (b : Quota (.pair j i) budget π init) (k : Fin n)
    (v : k ∈ ({j,i} : Set (Fin n))) : init k ≤ π k + budget k := by
  have := b.nonneg k v
  by_cases g : π k = init k
  · omega
  have t : 8 ≤ budget k := by
    have z := b.count k v {k} (fun u w => by
      obtain rfl := mem_singleton.mp w
      exact ⟨v,⟨v,v⟩,g⟩)
    simpa using z
  have := b.jump k v
  omega

theorem Quota.limit (b : Quota α budget π init) (s : Entire e α)
    (a : ℕ) (i : Fin n) (x : i ∈ α.zone) :
    NR15.Radius.slack a (π ∘ e) (init ∘ e) ≤ budget i := by
  let S : Finset (Fin m) := univ.filter fun j => π (e j) ≠ init (e j)
  have h := b.count i x (S.image e) (by
    intro j q
    obtain ⟨k,o,rfl⟩ := mem_image.mp q
    have g := active e s.size k
    exact ⟨g,s.one i x _ g,(mem_filter.mp o).2⟩)
  rw [card_image_of_injective _ e.injective] at h
  change 8 * ((min S.card (2*a+2):ℕ):ℤ) ≤ _
  omega

end NR53.Repair.Actual.Forest
