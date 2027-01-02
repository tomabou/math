import NR15.Tier.BgStorm
import NR15.Root.MdPeriod
import NR53.LapwingTableChange
import NR53.LapwingSitesCut
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Solo.Relaunch
open NR15.Root.Pivot
open NR15.Root.Mid
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Front (Pile)
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Phys NR53.Phys.Reader.Collect.Balance NR53.Branched.Rescan.Period
open NR15.Flag Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ₀ : ℝ}
  {n h t m j d d₀ i l k : ℕ} {T : ι → ℝ} {N H a b₀ M₀ Q₀ e₀ : ℕ} [NeZero n]
  {s : Fin n → Bool} {r ρ φ : Fin n → Fin n}
  {c : Upper (Fin n)} {π τ χ : Fin n → ℤ}
  {Q : FamilyOut F (Fin n)} {Δ : Set (Fin n)} {W Z : List (Fin n)}
  {A K : Form F (Fin n → F)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {u y : Ext F (Fin n → F)} {w b : ℤ} {V : Grid F}

open NR15.Tier.Track NR15.Root.Weave NR53.Branched.Restitch
open NR53.Branched.Reduce NR53.Branched.Reduce.Peel
open NR53.Postorder

variable {z : Shelf F} {v ω : Mem Bool}


open NR15.Root.Slice NR15.Root.Mid NR15.Root.Weave NR15.Root.Needles
open NR53.Postorder.Split NR53.Repair.Actual NR53.Wedge.Spin.Deferred.Nested.Cut
variable {D : Postorder.Split.Table} {p₀ : Mem ℕ} {G : Grid F} {Y : List (Fin n)}
  {r₁ : Fin n → Fin n} {Q₁ : FamilyOut F (Fin n)}
  {A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {C B : Form F (Fin n → F)} {q : Fin n → ℤ}

open NR53.Recovery NR53.Recovery.Book.Double NR53.Recovery.Mid.Fir NR53.Recovery.Mid.Fir.Fast
open NR53.Recovery.Mid.Fir.Fast.Segments NR53.Contacts NR53.Phys.Reader.Collect.Balance
open NR53.Postorder.Split.Pages.Compressed
variable {pin : Fin n → Fin n} {R : ℕ} {ξ : Mem ℕ} {live : Mem Bool}

open NR53.Phys.Recording
open scoped symmDiff
variable {p m₀ : ℕ} {S₀ S S' : Selection m₀} {J : Selection p}
  {sub : S ⊆ S₀} {a₀ : Branched.Layout p S n}
  {t₀ : Reprice.Task (Ordinary.Name p S₀) n}
  {dist : Prices m₀ h} {A' : Mat F m₀ p} {w₀ : Fin p → ℤ}
  {δ : ℤ} {η : Fin n → ℤ}
  {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {i₀ : Fin n}

open NR53.Wedge.Spin.Deferred.Ledger Skew
variable {I : Type} [Fintype I] [DecidableEq I] 
  {u₀ : Parent F I n k (mates (layout t₀))} {D₀ : I → Act F n}
  {log : Binder F} {j₀ : ℕ} {keep : Mem Bool} {answer : Packing.Choice}


open NR53.Repair NR53.Repair.Actual.Forest NR53.Repair.Actual.Middle.Veil
open NR53.Repair.Actual.Middle.Veil.Release NR53.Branched.Restart
open NR15.Flag.Lobby Matrix
variable {F₁ F₂ : Matrix (Fin n) (Fin n) F} {ζ ξ₀ : Upper (Fin n)} {π' : Fin n → ℤ}
    {P₁ P₂ : FamilyOut F (Fin n)} {A₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {x : Front.Cabinet F} {U : Grid F} {v₀ : Fin n → Fin n → Prop}

open NR53.Phys.Reader NR53.Front.Look
open NR53.Wedge.Spin.Deferred.Mixed NR53.Wedge.Spin.Fold
variable {flags : Mem Bool} {names : Mem ℕ} {f : Fin n → Fin n} {P₀ : FamilyOut F (Fin n)}
  {E₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {O : Form F (Fin n → F)} {σ : Fin n → ℤ} {α : Spin.Structure (Fin n)}


variable (t' : Docket a₀ c f (localPeer a₀ c) π σ d x V names flags F₁
    ξ₀ P₀ A₁ B ζ P₁ E q P₂ A₂ C)
include t'

theorem outer (i : Fin n) (h : i ∉ c.zone) :
    q i = actual n x i ∧ actual n x i = leafPrice n x i := by
  obtain ⟨_,_,_,u⟩ := t'.transcript
  have v : i ∉ ξ₀.zone := by rwa [t'.zone]
  have eq : actual n x i = leafPrice n x i := t'.served.shaved.outside _ v
  exact ⟨(t'.served.renewed.outside _ (by rwa [t'.same])).trans
    ((u.off _ v).trans eq.symm),eq⟩

theorem solo (sp : Nested.Space a₀ c) (j : ↥S)
    (r : leafPrice n x (a₀.unit j) = -(2*dist.price j.val)) :
    blend (.refl _) ζ η (actual n x) (a₀.unit j) = -(2*dist.price j.val) := by
  have u : a₀.unit j ∉ c.zone := by
    rw [sp.cover]
    rintro ⟨i,z⟩
    exact a₀.apart _ _ z
  have h : a₀.unit j ∉ ζ.hidden := fun v => u (by rw [← t'.same];exact ζ.hidden_subset v)
  rw [blend_ordinary h,(outer t' _ u).2,r]

theorem anchor (tags : Refill.Labels f ρ c) (v : Weave.Anchored N H a c ρ s) :
    Weave.Anchored N H a ζ f s := by
  intro l U h i u
  have h' := sites_back t'.served.shaved.change h
  have k : i ∈ c.hidden := by rw [← t'.hidden];exact h.below u
  obtain ⟨l',l₀,β,d,e,q,_⟩ := Match.spot t'.items (h'.zone u) k
  obtain ⟨_,_,z,_⟩ := t'.transcript
  obtain ⟨rfl,rfl⟩ := unique_site z.kept.clean.build.separate h' d u q
  rw [(named tags e q).1]
  exact v e i q

variable (d₁ : Docket a₀ c f (localPeer a₀ c) π (signs (rowBits n d)) d x V names flags F₁
    ξ₀ P₀ A₁ B ζ P₁ E q P₂ A₂ C)
omit t'
include d₁

theorem scene (sp : Nested.Space a₀ c)
    (old : History (mates a₀) k c ρ π (signs (rowBits n d)) E₀ η δ)
    (pay : PayIn c f π (leafPrice n x))
    (p : Brief.PairRates a₀ J w₀ η)
    (solo' : ∀ j : ↥S, leafPrice n x (a₀.unit j) = -(2*dist.price j.val))
    (b : Spin.physical A = F₁)
    (rep : Branched.Represents A' J S a₀ (reads A E₀)) :
    Scene A' w₀ dist J a₀ ζ f (actual n x) q (signs (rowBits n d)) P₂ A₂ C E₀
      (blend (.refl _) ζ η (actual n x)) := by
  have ok := d₁.upper
  refine ⟨sectioned d₁ sp,ok.tape.clean.build,sign_odd _,ok.uniform,ok.direct,?_,
    ⟨balanced d₁ sp old pay p,fun j => solo d₁ sp j (solo' j)⟩,?_⟩
  · intro i h
    exact (outer d₁ _ (by rwa [← d₁.same])).1
  apply real old (legal d₁) (still d₁ sp.pairs) _ rep
  rw [b,d₁.changed]

end NR15.Root.Solo.Relaunch
