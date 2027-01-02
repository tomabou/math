import NR15.Tier.WcStore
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


theorem Recorded.replace (w : Recorded budget a α A₀ P σ init κ c π' κ' d l op)
    (odd : ∀ i, σ i % 2 = 1) (z : ∀ i ∈ α.zone, P i = P' i ∧ σ i = σ' i) :
    Recorded budget a α A₀ P' σ' init κ c π' κ' d l op := by
  obtain ⟨β,U,A₁,Q,G,D,O,h,u,back,len,f,t⟩ := w.issued
  refine ⟨w.fees,w.length,β,U,A₁,Q,G,D,O,.adjust h odd ?_,u.change ?_,back.change (fun i m => (z i m).1) (fun _ _ => rfl),len,f,t⟩
  · rw [u.move.size]
    exact fun i v => ⟨rfl,rfl,(z i v).2⟩
  exact fun i v => ⟨(z i v).1,rfl,(z i v).2⟩


theorem Recorded.merge
    (u : Recorded budget a α A₀ P σ init κ c π' κ' d k₁ op)
    (v : Recorded budget a α' E₀ P σ init κ (c+α.nodes) π' κ' (d+k₁) k₂ op)
    (t : Kept (orderTag n κ).Known r₀ c α π P σ P₀ A₀)
    (w : Kept (orderTag n κ).Known r₀ (c+α.nodes) α' π P σ P₁' E₀)
    (e : Disjoint α.zone α'.zone) (odd : ∀ i, σ i % 2 = 1) :
    Recorded budget a (.merge α α') (A₀.trans E₀) P σ init κ c π' κ' d (k₁+k₂) op := by
  obtain ⟨β,U,A₁,Q,G,D,O,h,x,w₁,r₁,f₁,t₁⟩ := u.issued
  obtain ⟨γ,V,E₁,R,H,B,C,h',y,w₂,r₂,f₂,t₂⟩ := v.issued
  let p := fun i => if i ∈ α.zone then Q i else R i
  obtain ⟨g,z⟩ := x.renew (Q':=p) h odd (fun i b => (ite_eq_left b).symm)
  obtain ⟨g',z'⟩ := y.renew (Q':=p) h' odd
    (fun i b => (ite_eq_right (Set.disjoint_left.mp e.symm b)).symm)
  have b : Disjoint β.zone γ.zone := by rw [x.move.size,y.move.size];exact e
  have s : Kept (orderTag n κ').Known true (d+β.nodes) γ π' p σ V E₁ := by rw [r₁];exact g'
  refine ⟨fun i a => a.elim (u.fees i) (v.fees i),?_,_,_,_,p,_,_,_,.merge g s b,
    z.merge z' e,?_,by rw [Spin.Structure.nodes,r₁,r₂],fun j => ⟨f₁ j,f₂ j⟩,?_⟩
  · intro i a
    rw [Spin.Structure.nodes,duration_add,duration_add]
    rcases a with a|a
    · have b := Set.disjoint_left.mp e a
      have j := duration_off h' (show i ∉ γ.zone by rw [y.move.size];exact b)
      rw [r₂] at j
      rw [j,duration_off w b,Nat.add_zero,Nat.add_zero]
      exact u.length i a
    have b := Set.disjoint_left.mp e.symm a
    have j := duration_off h (show i ∉ β.zone by rw [x.move.size];exact b)
    rw [r₁] at j
    rw [j,duration_off t b,Nat.zero_add,Nat.zero_add]
    exact v.length i a
  · exact (w₁.change (fun _ _ => rfl) (fun _ b => (ite_eq_left b).symm)).merge
      (w₂.change (fun _ _ => rfl) (fun _ b => (ite_eq_right (Set.disjoint_left.mp e.symm b)).symm)) e
  rintro i (a|a)
  · exact (t₁ _ a).unchanged (x.localGauge.row_left y.localGauge e a).symm
  exact (t₂ _ a).unchanged
    (x.localGauge.row_else y.localGauge e (Set.disjoint_left.mp e.symm a)).symm



end NR53.Repair.Actual.Forest
