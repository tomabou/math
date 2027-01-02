import NR15.Flag.ChimeCredit
import NR15.Flag.ChimeLink
import NR15.Root.MdFolioPins
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.Chime
open NR53.Branched NR53.Branched.Refill NR53.Repair NR53.Repair.Actual
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Deferred.Ledger.Columns
open NR53.Phys NR53.Phys.Bands NR53.Front
open NR15.Root NR15.Root.Weave NR15.Root.Slice NR15.Root.Tidy
open Matrix Finset Skew Module
open scoped Classical
local notation "idx" => NR53.Wedge.Spin.Deferred.Nested.Cut.Lens.rank
variable {F : Type} [Field F] [DecidableEq F] {n k l o N H b M : ℕ}
  {π π₁ τ p : Fin n → ℤ} {ρ θ : Fin n → Fin n} {χ : Fin n → Bool}
  {c d : Upper (Fin n)} {μ ν : Replace.Packet F} {f : Mem ℕ} {I : Finset ℕ}
  {m lit : Mem Bool} {i j : Fin n} {Z : Set (Fin n)} {z : Lens F} {r : Size}
  {Q : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

open NR15.Flag.Lobby NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
open NR15.Root.Mid NR15.Root.Tilt Lens
variable [NeZero n] {ψ : Fin n → Bool} {w : Set (Fin n) → Bool → Prop}
  {a : ℕ} {r₀ : Option ℕ} {h : Shelf F} {p₀ : Mem ℕ} {D : Postorder.Split.Table}
  {α β : Spin.Structure (Fin n)} {l₀ : ℤ}

open NR15.Root.Cargo NR53.Wedge.Spin.Deferred.Ledger.Masks
open NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette
variable {V : Type} [Fintype V] [DecidableEq V] {rel : Fin n → Fin n → Prop}
    {P : Parent F V n o rel} {start : V → ℕ} {rates : ℕ → ℕ} {entries : V → Act F n}
    {g u v : Part F n} {j₀ : V}
local notation "emb" => Function.Embedding.refl (Fin n)

theorem Timed.link (r₁ : Timed P start u g entries rates)
    (s : v.shape.Separate)
    (k : ∀ l α, v.shape.Site l α ↔ u.shape.Site l α)
    (e : v.shape.hidden ⊆ g.shape.hidden)
    (pos : ∀ l α, g.shape.Site l α → 0 < l)
    (m₀ : ∀ l α, v.shape.Site l α → ∀ i ∈ α.zone, sizeAt N H v.bits α.zone (v.owner i) =
      sizeAt N H u.bits α.zone (u.owner i))
    (r₂ : ∀ x i, amount n v.chart v.bits (tax N H x v.bits) i =
      amount n g.chart g.bits (tax N H x g.bits) i +
      ∑ k ∈ range u.chart.1, applied u rates N H x i k) :
    Link N H u g v (credit P start u N H) := by
  refine ⟨s,k,e,pos,m₀,?_,?_⟩
  · intro a i
    have b := r₂ (some a) i
    rw [r₁.split,← add_assoc] at b
    exact b
  intro l α t i w
  have b := r₂ none i
  rw [r₁.split,← add_assoc,charged_none,charged_none,added_at r₁.tidy t w] at b
  rw [ite_eq_left (show tax N H none g.bits α.zone (g.bits (g.owner i)) from trivial)] at b
  exact b

variable {stub : TagBase F} {active : Mem Bool} {flags : Mem ℕ}

theorem Timed.build (r₁ : Timed P start u g entries rates)
    (cu : NR15.Root.Cargo.Reserve P start stub N H a b M u active flags) (cv : Covers P.pieces v.shape)
    (s : v.shape.Separate) (pos : ∀ l α, g.shape.Site l α → 0 < l)
    (m₀ : ∀ l α, v.shape.Site l α → ∀ i ∈ α.zone, sizeAt N H v.bits α.zone (v.owner i) =
      sizeAt N H u.bits α.zone (u.owner i))
    (r₂ : ∀ x i, amount n v.chart v.bits (tax N H x v.bits) i =
      amount n g.chart g.bits (tax N H x g.bits) i +
      ∑ k ∈ range u.chart.1, applied u rates N H x i k) :
    Link N H u g v (credit P start u N H) := by
  refine r₁.link s (fun l α => (cv.site l α).trans (cu.covers.site l α).symm) ?_ pos m₀ r₂
  intro i hi
  have y := (cu.covers.part i).mpr ((cv.part i).mp hi)
  exact (r₁.synced.hidden i).mpr ((cu.zone i).mp (u.shape.hidden_subset y))

end NR53.Wedge.Spin.Deferred.Nested.Cut.Chime
