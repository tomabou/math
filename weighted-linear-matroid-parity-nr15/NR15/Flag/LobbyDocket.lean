import NR15.Flag.LobbyFinish
import NR15.Flag.LobbyApproved
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lobby
open NR53 Finset Skew Skew.Hubs Wedge Phys Front
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle Veil Veil.Release
open NR53.Branched NR53.Branched.Refill NR53.Branched.Restart
open NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open Phys.Reader
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p n h k : ℕ} {A : Mat F r p}
    {w : Fin p → ℤ} {J K : Selection p} {S S₀ T : Selection r}
    {L : Prices r h} {a : Layout p S n} {e : Reprice.Task (Ordinary.Name p S₀) n}
    {s : S ⊆ S₀} {c d : Upper (Fin n)} {α β : Spin.Structure (Fin n)}
    {f ρ φ : Fin n → Fin n} {π q τ σ η : Fin n → ℤ}
    {Q : FamilyOut F (Fin n)}
    {E A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {δ l l' : ℤ} {j i : Fin n} {P : Set (Fin n)}

open NR53.Branched.Rescan.Period NR53.Branched.Rescan.Period.Bound
open NR53.Wedge.Recover NR53.Wedge.Spin.Deferred.Ledger
variable [NeZero n] {U H : Type} [Fintype U] [Fintype H] {D : Family F (Fin n) U} {R : Hubs D H}
    {Y : H → FamilyOut F (Fin n)} {x y : Cabinet F} {v : Grid F}
    {B K₀ : Matrix (Fin n) (Fin n) F}
    {M₀ : (Fin n → F) →ₗ[F] (Fin n → F)}
    {G : Wedge.Form F (Fin n → F)} {m : Menu n}


variable {κ : Replace.Packet F} {M₁ : ℕ} {t : ℕ}
    {Y' : Grid F} {X : Depot F} {b : Mem ℕ} {g : Mem Bool}
    {K₁ : Matrix (Fin n) (Fin n) F} {M₁' : (Fin n → F) →ₗ[F] (Fin n → F)}

open NR53.Front.Look
variable {rows : ℕ}


open NR53.Wedge.Spin.Deferred.Mixed
variable {μ : Fin n → Fin n} {V₀ : Grid F} {names : Mem ℕ} {virtual : Mem Bool}
    {P₀ P₁ P₂ : FamilyOut F (Fin n)}
    {A₁ A₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {ζ : Upper (Fin n)} {N : Wedge.Form F (Fin n → F)}

structure Docket (a : Layout p S n) (c : Upper (Fin n)) (f μ : Fin n → Fin n)
    (π σ : Fin n → ℤ) (d : ℕ) (y : Cabinet F)
    (V₀ : Grid F) (names : Mem ℕ) (virtual : Mem Bool)
    (B : Matrix (Fin n) (Fin n) F)
    (ξ : Upper (Fin n)) (Q : FamilyOut F (Fin n))
    (A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (G : Wedge.Form F (Fin n → F)) (ζ : Upper (Fin n))
    (P₁ : FamilyOut F (Fin n)) (E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (q : Fin n → ℤ) (P₂ : FamilyOut F (Fin n))
    (A₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (N : Wedge.Form F (Fin n → F)) : Prop where
  transcript : ∃ K M, Printed (menu a c π (leafPrice n y) σ) f c.zone y
    (Uncut.change K M) M ξ Q A₁ ∧ Present c.zone y K M ξ A₁ G
  items : Matches (menu a c π (leafPrice n y) σ) f ξ
  zone : ξ.zone = c.zone
  physical : Spin.physical (forestForm G A₁) = B
  served : Dispatched n d y f μ V₀ names virtual ξ Q A₁ G ζ P₁ E q P₂ A₂ N

theorem partners (e : Reprice.Task (Ordinary.Name p S₀) n) :
    Refill.Partners (realm e) := by
  intro i h
  obtain ⟨j,rfl|rfl⟩ := Restart.external h
  · exact ⟨_,gate_out e j,(gate_pair e j).symm⟩
  exact ⟨_,unit_out e j,gate_pair e j⟩

set_option maxHeartbeats 1200000 in
theorem Finished.dispatch (t : Finished a c e f π σ rows y v B)
    (o : Origin c κ a e f ρ π σ M₁)
    (z : c.Lasting ρ σ) (l : Mixed.Spacious c)
    (pa : Partners a c μ) (side : ∀ i, rowBits n rows (μ i) = rowBits n rows i)
    (board : Flip.Encodes (rawBoard n rows V₀) B (rowBits n rows))
    (j : ∀ i : Fin n, names i.val = (effective c.zone f i).val)
    (u : ∀ i : Fin n, virtual i.val = true ↔ i ∈ c.hidden) :
    ∃ ξ Q A₁ G ζ P₁ E q P₂ A₂ N, Docket a c f μ π σ rows y V₀ names virtual B
      ξ Q A₁ G ζ P₁ E q P₂ A₂ N := by
  obtain ⟨fix,K₀,M₀,w,rfl⟩ := t.stage
  let z₀ : Account n := ⟨f,fix,leafPrice n y⟩
  have p := t.permit
  obtain ⟨P,h⟩ := (rootbook w).shelfFamily
  obtain ⟨ξ,Q,A₁,b,_⟩ := Permit.read (τ:=z₀) p w h
  have g := b.present p w
  have a' := approved pa t.last.charges o.labels o.even z l
  have r : Approved (menu a c π (leafPrice n y) σ) f μ (leafPrice n y)
      (Front.paint n y.1.1) c.zone := by rw [t.last.paint];exact a'
  have x : ∀ i ∈ c.zone, ∀ k, f k = f i → k ∈ c.zone := fun i h k e =>
    (Spin.Structure.member (Glass.sameZone o.labels h e.symm)).2
  have l' : Refill.Partners c.zone := by rw [o.area];exact partners _
  rw [← Match.hidden b.leaves b.zone] at u
  obtain ⟨ζ,P₁,E,q,P₂,A₂,N,d'⟩ := b.dispatch (names:=names) (virtual:=virtual) g r t.source board side j u o.fixed x l'
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,⟨_,_,b,g⟩,b.leaves,b.zone,g.full,d'⟩

end NR15.Flag.Lobby
