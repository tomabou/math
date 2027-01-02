import NR15.Lith.Travel
import NR15.Lith.Focus
import NR53.RestartSorted
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Lith



open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Skew Finset
open scoped symmDiff
variable {F : Type} [Field F] {n r p h : ℕ} {S T : Selection r} {A : Mat F r p}
  {L : Prices r h} {c w : Fin p → ℤ} {J K U V : Selection p} {a : Layout p S n}
  {π ρ q s : Fin n → ℤ} {α β : Spin.Structure (Fin n)}
  {P : FamilyOut F (Fin n)} {b : Bool} {X Y : List (Fin n)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M N C : Matrix (Fin n) (Fin n) F} {H : Form F (Fin n → F)}
variable [DecidableEq F]
variable {κ : Archive F (Fin n)}


open NR15.Labels NR15.Height
variable {f d : Ext F (Fin n → F) →ₗ[F] F}
open NR53.Front NR53.Skew.Hubs NR53.Phys NR53.Phys.Reader NR53.Branched.Restart
variable {τ : Reprice.Task (Ordinary.Name p S) n} {k o : ℕ} {R : Refill.File F}
  {Y₀ : Tableau F} {t : Replace.Packet F}

theorem twins (u : Aligned (layout τ) α) (e : Built b α π q s P B) :
    α.Pairs (fun i j => realPair τ i j ∨ realPair τ j i) := by
  apply Spin.Structure.pairs_of_closed _ (layout τ).order u.closed _ e
  intro i h k _ ne v
  rw [u.zone] at h
  obtain ⟨⟨j,c⟩,rfl⟩ := h
  have z := (v {j}).mp ((layout τ).real.mpr ⟨j,mem_singleton_self j,c,rfl⟩)
  obtain ⟨b,g,t,rfl⟩ := (layout τ).real.mp z
  have y := mem_singleton.mp g
  subst b
  cases c <;> cases t
  · exact (ne rfl).elim
  · exact .inr ⟨j,rfl,rfl⟩
  · exact .inl ⟨j,rfl,rfl⟩
  · exact (ne rfl).elim

def replay (τ : Reprice.Task (Ordinary.Name p S) n) (k : ℕ) (x : Tableau F)
    (t : Replace.Packet F) : Refill.File F :=
  (((k,x,t),(Branched.ordered n k x t).result), fun i =>
    if h : i < n then (Recording.label τ ⟨i,h⟩).val else 0)

theorem route (a₀ : Archived (layout τ) α q Y₀ b t)
    (u : Flip.Encodes Y₀.1 (readable n Y₀) (rowBits n k)) :
    ∃ β P B, ∃ H : Form F (Fin n → F), Aligned (layout τ) β ∧
    β.Pairs (realPair τ) ∧ t.1 = β.nodes ∧
    Refill.Orders (replay τ k Y₀ t) b 0 β (leafFees n Y₀) q (tones n k) P B ∧
    Legal q (tones n k) H ∧ Blank β H ∧ Spin.physical (forestForm H B) = readable n Y₀ := by
  obtain ⟨P₀,A₀,H₀,z,l,b₀,v⟩ := a₀.stored
  rw [show (fun i : Fin n => Y₀.1.2.1 i.val) = rowBits n k from funext u.color] at z l
  have z₁ := (Branched.Ordered.read u z a₀.length b₀ v).1
  obtain ⟨β,P,h,d,r,_⟩ := z₁.orient (twins a₀.sites z.taped.built) (Refill.odd _ _)
  exact ⟨β,P,A₀,H₀,⟨h.zone.trans a₀.sites.zone,Restart.cycles d⟩,
    d,a₀.length.trans h.nodes.symm,r,l,h.blank b₀,v⟩

end NR15.Lith
