import NR15.Tier.BfStorm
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


theorem matched : c.full.Pairs (mates a₀) ↔
    Tests (mates a₀) (fun _ α => α.Pairs (mates a₀)) c := by
  induction c with
  | real | cut => exact Iff.rfl
  | merge _ _ v w => exact and_congr v w
  | rise _ _ v => exact v

variable (t' : Docket a₀ c f (localPeer a₀ c) π σ d x V names flags F₁
    ξ₀ P₀ A₁ B ζ P₁ E q P₂ A₂ C)
include t'

theorem sectioned (s : Nested.Space a₀ c) : Nested.Space a₀ ζ :=
  ⟨t'.same.trans s.cover, matched.mpr (t'.served.shaved.change.labels _ _
    (matched.mp (Match.pairs t'.items s.pairs)))⟩

theorem registered {V₀ : Base I n} (sep : c.Separate) (lg : Spacious c)
    (tags : Refill.Labels f ρ c) (pay : PayIn c f π (leafPrice n x))
    (v : Synced (.refl _) V₀ D₀ c ρ π σ) :
    Synced (.refl _) V₀ D₀ ζ f (actual n x) σ := by
  have u := Match.retain t'.items sep t'.zone tags pay v
  have y := t'.served.shaved.change
  obtain ⟨_,_,b,_⟩ := t'.transcript
  refine ⟨u.valid,?_,fun i h => u.all i (by rwa [← y.hidden])⟩
  intro g
  obtain ⟨l,α,d,g⟩ := u.hit g
  have s := (sites_eq y b.kept.clean.build.separate (Match.room t'.items lg)).mpr d
  refine ⟨_,_,s,g.reach,g.zone,g.pin,?_,g.hue⟩
  intro i h
  exact (t'.served.shaved.fixed _ (s.below h)).2.trans (g.fee _ h)

theorem balanced (s : Nested.Space a₀ c)
    (old : History (mates a₀) k c ρ π σ E₀ η δ)
    (pay : PayIn c f π (leafPrice n x))
    (v : Brief.PairRates a₀ J w₀ η) :
    Brief.PairRates a₀ J w₀ (blend (.refl _) ζ η (actual n x)) := by
  have y := Match.rates t'.items s t'.zone old pay v
  intro g
  rw [← y g]
  have e : a₀.leg (g,false) ∈ c.hidden ↔ a₀.leg (g,true) ∈ c.hidden := by
    constructor
    · intro h
      exact (Layout.peer_leg a₀ g false) ▸ peer_hidden s.pairs _ h
    intro h
    exact (Layout.peer_leg a₀ g true) ▸ peer_hidden s.pairs _ h
  by_cases b : a₀.leg (g,false) ∈ c.hidden
  · rw [blend_hidden (show _ ∈ ζ.hidden by rw [t'.hidden]; exact b),
        blend_hidden (show _ ∈ ζ.hidden by rw [t'.hidden]; exact e.mp b),
        blend_hidden b,blend_hidden (e.mp b)]
  have h := mt e.mpr b
  rw [blend_ordinary (show _ ∉ ζ.hidden by rw [t'.hidden];exact b),
      blend_ordinary (show _ ∉ ζ.hidden by rw [t'.hidden];exact h),
      blend_ordinary b,blend_ordinary h]
  exact t'.served.shaved.sums _ _ (partners_local a₀ c _ _ b) (partners_local a₀ c _ _ h)

end NR15.Root.Solo.Relaunch
