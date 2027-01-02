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


theorem restore_wide (x : Entire e α) (w : Fits e A₀ T₀) (p₀ : Placed a τ₀ e)
    (hst : σ ∘ e = tones m x₀.rows)
    (g : Stitched cost τ₀ x₀ η (P ∘ e) π₀ (physical (form T₀)) K₀ (mat T₀)
      κ₀ (π ∘ e) (Q ∘ e) G₀)
    (b₀ : ∀ i ∈ α.zone, cost ≤ budget i)
    (d : Back.Inserted e (orderTag n κ) (orderTag m κ₀) c)
    (odd : ∀ i, σ i % 2 = 1) :
    ∃ β U A₁ D O, Kept (orderTag n κ).Known true c β π Q σ U A₁ ∧
      Shifted a α β P Q σ A₀ A₁ (inflate e G₀) D O ∧
      BackOn α.zone budget P Q D ∧ β.nodes = κ₀.1 ∧ (∀ V, β.Closed (a.order V)) := by
  obtain ⟨ζ,D₀,M₀,_,_,ws,_,v,s,b,_,book⟩ := g.pending
  have shade (i j : Fin m) (u : D₀ i j ≠ 0) : σ (e i) = σ (e j) := by
    change (σ ∘ e) i = (σ ∘ e) j
    simp only [hst,tones,Branched.signs,s i j u]
  rw [← hst] at book
  obtain ⟨Y₁,T₁,Q₀,h,rfl,l,r,_,z⟩ := book.saved
  obtain ⟨β,U,A₁,t,k,y⟩ := restore_piece x w p₀ v shade g.pair b h book.full l r z d odd
  refine ⟨β,U,A₁,_,_,k,y,?_,t.nodes.symm.trans book.size.symm,(p₀.closed t).mp book.pairs⟩
  rw [x.size] at b₀ ⊢
  exact backOn_inflate e ws b₀

structure Recorded (budget : Fin n → ℤ) (a : Layout p S n) (α : Spin.Structure (Fin n))
    (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (P σ init : Fin n → ℤ) (κ : Replace.Packet F) (c : ℕ)
    (π' : Fin n → ℤ) (κ' : Replace.Packet F) (d l : ℕ) (op : Sparse.Diagonal F) : Prop where
  fees : Assigned a α.zone init π'
  length : ∀ i ∈ α.zone, |π' i - init i| + (duration κ' d l i.val : ℤ) ≤
    (duration κ c α.nodes i.val : ℤ)
  issued : ∃ β U A₁ Q G D O, Kept (orderTag n κ').Known true d β π' Q σ U A₁ ∧
    Shifted a α β P Q σ A₀ A₁ G D O ∧ BackOn α.zone budget P Q D ∧ β.nodes = l ∧
    (∀ V, β.Closed (a.order V)) ∧ (∀ i ∈ α.zone, Line op G i)


theorem PieceIn.record_window (v : PieceIn e τ₀ κ c π σ init J x)
    (z : Saved e y π' κ' d op) (l : Placed a τ₀ e)
    (s : Entire e α) (o : x.file.count = α.nodes)
    (w : Fits e A₀ T₀)
    (t : Trusted cost τ₀ x.file η (P ∘ e) (init ∘ e)
          (physical (form T₀)) (inward T₀) (mat T₀) y)
    (r₀ : ∀ i ∈ α.zone, cost ≤ budget i)
    (odd : ∀ i, σ i % 2 = 1) :
    Recorded budget a α A₀ P σ init κ c π' κ' d (page y).count op := by
  obtain ⟨κ₀,π₀,Q₀,G₀,vs',op',g,_,m₀,rfl⟩ := t.realizes
  have out : Back.Inserted e (orderTag n κ') (orderTag m κ₀) d := z.tape
  have y : π' ∘ e = π₀ := funext fun i => (z.prices i).trans (pad_axis _ _ i)
  rw [← y,← Back.back e Q₀ 1] at g
  obtain ⟨β,U,A₁,D,O,h,r,delta,u,f⟩ := restore_wide s w l v.signs g r₀ out odd
  refine ⟨?_,?_,β,U,A₁,_,_,D,O,h,r,delta,u,f,?_⟩
  · rw [s.size];exact assigned_here l v.toll g.toll
  · rw [s.size]
    rintro _ ⟨i,rfl⟩
    change _ + (duration κ' d κ₀.1 (e i).val : ℤ) ≤ _
    rw [duration_insert out,← o,duration_clip v.area]
    exact g.lengths i
  rw [s.size]
  rintro _ ⟨i,rfl⟩
  exact z.lines.line m₀ i



end NR53.Repair.Actual.Forest
