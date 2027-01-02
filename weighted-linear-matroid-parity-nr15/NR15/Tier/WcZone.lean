import NR15.Tier.WbDispatch
import NR15.Tier.UdRecord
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


structure BackOn (X : Set (Fin n)) (budget P Q : Fin n → ℤ)
    (D : Matrix (Fin n) (Fin n) F) : Prop where
  localD : Block X D⁻¹
  fee : ∀ i ∈ X, ∀ j, D⁻¹ i j ≠ 0 → Q j ≤ P i + budget i

theorem BackOn.one (F : Type) [Field F] (w : ∀ i ∈ X, Q i ≤ P i + budget i) :
    BackOn X budget P Q (1 : Matrix (Fin n) (Fin n) F) := by
  constructor
  · rw [inv_one,Block,sub_self]
    exact fun _ _ h => (h rfl).elim
  rw [inv_one]
  intro i h j v
  have : i = j := by_contra fun a => v (Matrix.one_apply_ne a)
  rw [← this]
  exact w i h

theorem BackOn.change (t : BackOn X budget P Q D) (a : ∀ i ∈ X, P i = P' i)
    (b : ∀ i ∈ X, Q i = Q' i) : BackOn X budget P' Q' D := by
  refine ⟨t.localD,?_⟩
  intro i h j v
  rw [← a _ h,← b _ (t.localD.within v h)]
  exact t.fee i h j v

theorem BackOn.merge (t : BackOn X budget P Q D) (u : BackOn Y₀ budget P Q D')
    (h : Disjoint X Y₀) : BackOn (X ∪ Y₀) budget P Q (D*D') := by
  constructor
  · rw [Matrix.mul_inv_rev, u.localD.comm t.localD h.symm]
    exact t.localD.mul u.localD h
  rw [Matrix.mul_inv_rev,u.localD.comm t.localD h.symm]
  rintro i (g|g) j v
  · rw [t.localD.row_left u.localD h g] at v
    exact t.fee _ g _ v
  rw [t.localD.row_else u.localD h (Set.disjoint_left.mp h.symm g)] at v
  exact u.fee _ g _ v

theorem backOn_inflate (e : Fin m ↪ Fin n)
    (w : NR15.Radius.Window (P ∘ e) (Q ∘ e) D₀ cost)
    (b : ∀ i ∈ Set.range e, cost ≤ budget i) :
    BackOn (Set.range e) budget P Q (inflate e D₀) := by
  have x := inflate_block e D₀⁻¹
  have y := inflate_block e D₀
  have r : (inflate e D₀)⁻¹ = inflate e D₀⁻¹ := by
    apply Matrix.inv_eq_left_inv
    apply (x.same y).recover
    · rw [Block,sub_self];exact fun _ _ h => (h rfl).elim
    rw [x.slice,inflate_slice,inflate_slice,w.reverse,Matrix.submatrix_one_embedding]
  constructor
  · rw [r];exact x
  rw [r]
  rintro _ ⟨i,rfl⟩ j v
  obtain ⟨k,rfl⟩ := x.within v ⟨i,rfl⟩
  rw [inflate_at] at v
  exact (w.back _ _ v).trans (add_le_add le_rfl (b _ ⟨i,rfl⟩))

end NR53.Repair.Actual.Forest
