import NR15.Bridge.History
import NR53.RestartSorted
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bridge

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
open NR53.Repair NR53.Repair.Actual.Forest
variable {G : Matrix (Fin n) (Fin n) F}
open NR53.Repair.Actual NR53.Phys NR53.Wedge.Spin.Crop
variable {m : ℕ} {e : Fin n ↪ Fin m} {a₀ : Layout p S m} {a₁ : Layout p T n}
  {α₀ : Spin.Structure (Fin m)} {π₀ ρ₀ q₀ s₀ : Fin m → ℤ}
  {B₀ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {M₀ N₀ : Matrix (Fin m) (Fin m) F} {H₀ : Form F (Fin m → F)}
  {Z₀ : List (Fin m)} {P₀ : FamilyOut F (Fin m)} {b₀ : Bool}
  {D : Matrix (Fin n) (Fin n) F}
  {W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {φ : (Fin n → F) →ₗ[F] (Fin m → F)}
variable {τ ν : Reprice.Task (Ordinary.Name p T) n}
  {v : Addr} {l : Ordinary.Answer} {d k : ℕ} {x : Tableau F}
  {z : Front.Cabinet F} {q' : Fin n → ℤ}
  {B' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
open NR53.Branched.Restart
open scoped Classical
open NR53.Front NR53.Repair.Actual.Middle
variable {R : Matrix (Fin n) (Fin n) F}
  {W' : (Fin n → F) →ₗ[F] (Fin n → F)}

open NR53.Branched.Refill
variable {v₀ : Addr} {cc : Mem F} {xx : Branched.Shrink F}
set_option maxHeartbeats 1600000
theorem placed (p₀ : Labels.Exchange A L c a₀ J K T M₀ N₀)
    (m₀ : readable m xx.2.1 = N₀)
    (price₀ : weight q₀ (a₀.cuts T) = 2*NR53.cost L.price (S \ T))
    (z : Placed τ (a₀.restrict p₀.tie.sub) e xx v cc)
    (t : ∀ i, τ.toll (.inl i) = pairFee K (markedCost c J) i)
    (u : Holds A (markedCost c J) L K T (a₀.restrict p₀.tie.sub) d v₀ l xx.2.1)
    (b : Archived (a₀.restrict p₀.tie.sub) α₀ q₀ xx.2.1 true xx.2.2)
    (y : Branched.Twin (a₀.restrict p₀.tie.sub) (shades m xx.2.1))
    (a : Height.Away α₀ (a₀.cuts T)) :
    ∃ γ P₂ A₂ H₂, Supports A (markedCost c J) L K T l τ (clean (arrange xx v cc)) γ
      (maskFee τ (q₀ ∘ e)) P₂ A₂ H₂ ∧
      History τ A L c J K (maskFee τ (q₀ ∘ e)) (mat A₂) (topForm H₂ A₂) := by
  obtain ⟨C,s,basis,r,_⟩ := u.form
  obtain ⟨P₀,A₀,H,g,h,j,k⟩ := b.stored
  have w₀ : leafBits m xx.2.1 = s := funext r.color
  subst s
  rw [same_board r] at k
  have aa' := z.assigned
  obtain ⟨β,Q,D,f,v',d₀,aa₁⟩ := aa'.rebuild r (z.maps.includes b.sites) g b.length j k
  have area := z.maps.zone f b.sites
  have legs := z.maps.ends b.sites g.taped.built f
  obtain ⟨γ,Q₂,g',t',e',_⟩ := v'.orient legs (Refill.odd _ _)
  have s' : γ.nodes = α₀.nodes := g'.nodes.trans f.nodes
  have xx₀ : topForm (H.pull (incl F e)) D = C.submatrix e e :=
    (d₀.physical H).trans (congrArg (fun X => Matrix.submatrix X e e) k)
  have r' := aa'.board r
  rw [aa'.rows_first] at r'
  refine ⟨γ,Q₂,D,mute τ (H.pull (incl F e)),AlignedFile.clean ?_,?_⟩
  · refine ⟨aa'.bound,g'.zone.trans area,z.head,e',t',
      b.length.trans s'.symm,aa₁,?_,?_,g'.blank (f.blank j),z.light,z.names,z.mark,
      u.mask,?_,z.uniform,?_,?_,same_rate aa' z.maps u.cost,t⟩
    · intro i w
      have n : e i ∉ α₀.zone := f.mem.not.mp (area.symm ▸ w)
      change q₀ (e i) = leafFees _ xx.table i
      rw [aa'.fees]
      exact b.other _ n
    · change Wedge.Legal (q₀ ∘ e) (tones n xx.rows) (H.pull (incl F e))
      rw [← ztones aa']
      exact Spin.Crop.legal e h
    · rw [xx₀]
      exact r'
    · change Branched.Twin (Branched.layout τ) (tones n xx.rows)
      rw [← ztones aa']
      exact z.maps.twin y
    · rw [xx₀]
      exact z.maps.basis basis
  
  have g₁ := g.taped.built
  have h₁ := e'.kept.taped.built
  refine ⟨_,_,_,e,_,_,_,_,_,_,_,A₀,H,p₀,z.maps.pair,g₁,k.trans ((same_board r).symm.trans m₀),
    a,h,price₀,usable_eq (g'.zone.trans area) h₁
      (tracks d₀ g₁.operator g₁.confined.one h₁.operator h₁.confined.one),rfl,?_⟩
  change Spin.physical (forestForm (mute τ (H.pull (incl F e))) D) = _
  rw [mute_forest (g'.zone.trans area) h₁,d₀.forest]
  rfl


end NR15.Bridge
