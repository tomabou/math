import NR15.Root.HiLatched
import NR53.RestartSorted

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical
namespace Tuning
open NR53 NR53.Branched NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff

variable {F : Type} [Field F] [DecidableEq F] {n m d o r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) m}
  {a : Layout p S n} {e : Fin m ↪ Fin n} {V : Selection p}
  {i j k : Fin n} {x : Branched.Shrink F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}
variable {side₀ : Fin n → Bool} {γ : Spin.Structure (Fin m)}
  {y : Package F} {M : Form F (Fin m → F)} {A₂ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {P₂ : FamilyOut F (Fin m)} {c : Mem F} {root : Mem ℕ}
open Spin.Crop
variable {δ : Gap (Fin n)}

set_option maxHeartbeats 1000000 in
theorem bridge {v₀ : Addr} (z : Placed τ a e x v c) (t : ∀ i, τ.toll (.inl i) = pairFee J w i)
    (u : Holds A w L J S a d v₀ l x.2.1) (b : Latched δ a α q x.2.1 true x.2.2)
    (y : Twin a (shades n x.2.1)) :
    ∃ γ P₂ A₂ M, AlignedFile A w L J S l τ (arrange x v c) γ (q ∘ e) P₂ A₂ M ∧
      Located (δ.pull e) γ ∧ Bounded (δ.pull e) (q ∘ e) M := by
  obtain ⟨C,s,basis,r,_⟩ := u.form
  obtain ⟨P₀,A₀,H,g,h,j,k,o⟩ := b.stored
  have w₀ : leafBits n x.2.1 = s := funext r.color
  subst s
  rw [same_board r] at k
  have a' := z.assigned
  obtain ⟨β,Q,D,f,v',d₀,a₁⟩ := a'.rebuild r (z.maps.includes b.sites) g b.length j k
  have area := z.maps.zone f b.sites
  have legs := z.maps.ends b.sites g.taped.built f
  obtain ⟨γ,Q₂,g',t',e',_⟩ := v'.orient legs (Refill.odd _ _)
  have s' : γ.nodes = α.nodes := g'.nodes.trans f.nodes
  have x₀ : topForm (H.pull (incl F e)) D = C.submatrix e e :=
    (d₀.physical H).trans (congrArg (fun X => Matrix.submatrix X e e) k)
  have r' := a'.board r
  rw [a'.rows_first] at r'
  refine ⟨γ,Q₂,D,H.pull (incl F e),⟨a'.bound,g'.zone.trans area,z.head,e',t',
    b.length.trans s'.symm,a₁,?_,?_,g'.blank (f.blank j),z.light,z.names,z.mark,
    u.mask,?_,z.uniform,?_,?_,same_rate a' z.maps u.cost,t⟩,?_,?_⟩
  · intro i w
    have m : e i ∉ α.zone := f.mem.not.mp (area.symm ▸ w)
    change q (e i) = leafFees _ x.table i
    rw [a'.fees]
    exact b.other _ m
  · change Wedge.Legal (q ∘ e) (tones m x.rows) (H.pull (incl F e))
    rw [← ztones a']
    exact Spin.Crop.legal e h
  · rw [x₀]
    exact r'
  · change Twin (layout τ) (tones m x.rows)
    rw [← ztones a']
    exact z.maps.twin y
  · rw [x₀]
    exact z.maps.basis basis

  · intro i j y
    exact b.located _ _ (f.together.mp ((g'.same _ _).mp y))
  intro i j y
  rw [Spin.Crop.at_entry] at y
  exact o _ _ y

end Tuning
end NR15.Root.High
