import NR15.Tier.WcStore
import NR15.Tier.WcLimit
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


theorem Recorded.pass (limit : Quota α budget π init)
    (u : Kept (orderTag n κ).Known true c α π P σ P₀ A₀)
    (f : ∀ V, α.Closed (a.order V)) (odd : ∀ i, σ i % 2 = 1)
    (v : Copies n κ c κ' d α.nodes)
    (t : ∀ i ∈ α.zone, π' i = init i) (y : ∀ i ∈ α.zone, π i = init i)
    (g : ∀ i ∈ α.zone, op i.val = (i.val,1,0)) :
    Recorded budget a α A₀ P σ init κ c π' κ' d α.nodes op := by
  have x := u.taped.built
  refine ⟨assigned_no_change x f t,?_,α,P₀,A₀,P,1,1,_,
    .adjust (v.keep u) odd ?_,.still a σ x.operator x.confined (fun _ _ => rfl),
      BackOn.one _ (fun i z => le_add_of_nonneg_right (limit.nonneg i z)),rfl,f,
    fun i b => .self (g i b)⟩
  · intro i b
    simp [v.equal i,t i b]
  exact fun i b => ⟨(y i b).trans (t i b).symm,rfl,rfl⟩


theorem Recorded.bare (z : i ≠ j) (limit : Quota (.pair j i) budget π init) (h : ∀ k ∈ ({j,i} : Set (Fin n)), π k = P k)
    (f : ∀ V, (Spin.Structure.pair j i).Closed (a.order V)) (odd : ∀ i, σ i % 2 = 1)
    (t : ∀ k ∈ ({j,i} : Set (Fin n)), π' k = init k)
    (r : ∀ k ∈ ({j,i} : Set (Fin n)), π k ≤ init k)
    (g : ∀ k ∈ ({j,i} : Set (Fin n)), op k.val = (k.val,1,0)) :
    Recorded budget a (.pair j i) (LinearEquiv.refl _ _) P σ init κ c π' κ' d 0 op := by
  have x := Built.pair (r:=true) (F:=F) z h odd
  refine ⟨assigned_no_change x f t,?_,.pair j i,_,_,π',1,1,_,
    .pair z (fun _ _ => rfl) odd,.rise a σ x.operator x.confined ?_,?_,rfl,f,
    fun k b => .self (g k b)⟩
  · exact fun k b => by simp [duration,Spin.Structure.nodes,t _ b]
  · exact fun k b => by rw [t _ b,← h _ b];exact r _ b
  exact BackOn.one _ (fun k b => by rw [t _ b,← h _ b];exact limit.pair k b)



end NR53.Repair.Actual.Forest
