import NR15.Tier.WoDeliver
import NR15.Tier.WcLocal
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

open NR15.Small.Screen.Dual.Forecast.Sprint
theorem PieceIn.hot_history (v : PieceIn e τ₀ κ c π σ init J x)
    (quota : Quota α budget π init) (q : HotSolves solver) (l : Placed a τ₀ e)
    (s : Entire e α) (o : x.file.count = α.nodes)
    (u : ∀ V, α.Closed (a.order V)) (raw : RawAt α A₀ J)
    (h : Kept (orderTag n κ).Known r₀ c α π P σ P₀ A₀) (odd : ∀ i, σ i % 2 = 1) :
    ∃ η T₀, Fits e A₀ T₀ ∧
        Old.Source τ₀ x.file r₀ η (π ∘ e) (P ∘ e) (init ∘ e)
          (J.submatrix e e) (inward T₀) (mat T₀) ∧
        History τ₀ x.file x.spans x.1.2 r₀ η (π ∘ e) (P ∘ e) (init ∘ e)
          (J.submatrix e e) (inward T₀) (mat T₀) (solver x) := by
  obtain ⟨η,T₀,w,y⟩ := v.source l s o u raw h odd

  have z : Sparse.problem x.file x.spans x.1.2 x.2.1 (init ∘ e) = x := by
    rw [Sparse.problem,← v.next]
  have width : x.file.width = m := v.extent.width
  have next (i : Fin m) : x.2.2 i.val = init (e i) := by
    rw [v.next]; exact pad_axis (init ∘ e) 0 i
  obtain ⟨fast,slow,s₀,g,e₀⟩ := q
  rw [e₀]
  have rise (i : Fin m) : (init ∘ e) i ≤ (π ∘ e) i + 8 :=
    quota.jump _ (active e s.size i)
  have r : fitsJump x := by
    intro i b
    let j : Fin m := ⟨i,b.trans_eq width⟩
    change x.2.2 j.val ≤ x.file.table.2 j.val + 8
    rw [next j,← v.cost j]
    exact rise j
  obtain ⟨out,k,t,b,l⟩ :=
    deliver_history y v.extent v.valid v.root v.display v.mates rise
  rw [z] at t
  rw [ite_eq_left r,s₀ t (Nat.pos_of_ne_zero (NeZero.ne m)) l]
  exact ⟨η,T₀,w,y,b⟩

end NR53.Repair.Actual.Forest

