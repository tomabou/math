import NR15.Tier.KkDay
import NR15.Split.Flight
import NR15.Split.Masked
import NR15.Capture.Shaded
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Solo.Direct
open NR15.Root.Pivot
open NR15.Root.Mid
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Front (Pile)
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Phys NR53.Phys.Reader.Collect.Balance NR53.Branched.Rescan.Period
open NR15.Flag Finset
open scoped Classical
universe ug
variable {F : Type} [Field F] [DecidableEq F] {ι : Type ug} {δ₀ : ℝ}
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
variable {F₁ F₂ : Matrix (Fin n) (Fin n) F} {ξ₀ : Upper (Fin n)} {π' : Fin n → ℤ}
    {P₁ P₂ : FamilyOut F (Fin n)} {A₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {x : Front.Cabinet F} {U : Grid F} {v₀ : Fin n → Fin n → Prop}

open NR53.Phys.Reader NR53.Front.Look
open NR53.Wedge.Spin.Deferred.Mixed NR53.Wedge.Spin.Fold
variable {flags : Mem Bool} {names : Mem ℕ} {P₀ : FamilyOut F (Fin n)}
  {E₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {O : Form F (Fin n → F)} {σ : Fin n → ℤ} {α : Spin.Structure (Fin n)}

open NR53.Branched.Rescan.Period.Bound
variable {book : Fin n → ℤ} {V' : Grid F}

variable {z₀ : Shelf F} {g : Pivot.Scroller F}
open NR53.Repair.Actual.Middle.Veil.Pinnacle

open NR15.Flag.Rail
open NR53.Forest NR53.Branched.Events
open Phase Locations Graph
variable {L : TreeData} {paths : Locations m₀ L.1 (NR53.Forest.count L+1)}
    {φ₀ : Fin (NR53.Forest.count L+1) → ℕ}
    {wv : Mem ℤ} {a₂ : Mem ℕ} {h₂ : Mem F} {u₂ : Addr} {D₂ : Postorder.Split.Table}
    {R₀ : ℕ}

variable {t₁ : ℕ}
open Prefixes

open NR15.Root.Cargo NR15.Flag.Macro.Migrate NR15.Flag
open NR53.Branched.Rescan.Renew
variable {side : EntryData F} {f v₁ : Part F n} {ν : Fin n → Prop}
  {mask : Mem Bool} {ℓ : ℕ} {ζ : Upper (Fin n)}
  {κ η : Replace.Packet F}

open NR15.Root.Solo.Relaunch
open NR15.Flag.Tail
open NR53.Wedge.Spin.Crop
variable {e : Fin n ≃ Fin n} {o₀ o₁ x₀ x₁ : Mem Bool} {J' : Selection p}

open NR53.Phys.Bands
open NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
variable {solver : Sparse.Input F → Sparse.Stage F} {b₁ k₁ mass₀ : ℕ}
  {w₁ : Fin p → ℤ} {u₁ : Cargo.Platform F}

open NR53.Wedge.Spin.Deferred.Nested.Cycle
open NR15.Root.Rank
variable {f₁ : Part F n}

open NR15.Stairs
variable {p₁ : Pitch} {solver₁ : Book.Solver F} {u₃ : ℕ} {f₂ : Part F n}
  {c₀ : Mem ℕ} {j₁ : ℕ} {Δ₁ : Set (Fin n)}

variable {D₁ : I → Act F n} {log₁ : Binder F} {X : Finset (Fin n)}
  {ex : NR15.Exception.Solver.{ug} F}

open NR15.Flag.StaticCost
variable {B₀ : ℕ} {x : Entry F}

open NR15.Run
open NR15.Flag.StaticCost
variable {T₀ : ℝ}

variable {ns ds ps ms Ns Hs as₀ bs Ms rs levels ks vs js : ι → ℕ}
  {xs : ι → Entry F} {ys : ι → Packing.Choice} {zs : ι → Cargo.Dispatch F}
  {os os₁ xs₁ : ι → Mem Bool} {B₁ : Type} {inp : ι → B₁}

open NR15.Tenure NR15.Capture
variable {deck₀ : Stairs.Deck F} {clocks E₃ : Mem ℕ} {mk₀ : NR15.Chart.Marks F}


theorem agreement (eq : J' = J ∆ project (layout t₀) c Z) :
    AgreeOn t₀ J J' c.hidden := by
  intro j k
  rw [eq,mem_symmDiff,in_project]
  tauto

theorem exposed (space : Space (layout t₀) f.shape) (face : SeenAt t₀ J f)
    (eq : J' = J ∆ project (layout t₀) f.shape Z)
    (outer : ∀ i ∈ W, i ∉ f.shape.zone) (c₁ : f₁.shape = f.shape)
    (tone : f₁.bits = switched f.bits (Z++W)) :
    SeenAt t₀ J' f₁ := by
  intro j h
  rw [c₁] at h
  have a := face j h
  have b : (layout t₀).leg (j,false) ∉ W := fun q =>
    outer _ q (space.cover.symm ▸ Set.mem_range_self _)
  rw [tone,switched,eq,mem_symmDiff,in_project]
  by_cases l : (layout t₀).leg (j,false) ∈ Z <;> simp [l,b,h,← a]

theorem tag_clean (w : f.Day t₀ A' w₀ dist u₀ D₀ J S log j₀ N H a b₀ M₀)
    (tg : Tag t₀ A' J S u₀ D₀ f mk₀) :
    Tag t₀ A' J S u₀ D₀ (cleaned f live) mk₀ := by
  refine ⟨tg.face,fun r => ?_⟩
  have a := w.scene.build
  exact (tg.saved r).trim a (Parent.historic w.bound).axes (fun i p => Or.inl p)
    (by
      rintro i (⟨j,rfl⟩|⟨j,rfl⟩)
      · exact Or.inl (w.seats.cover.symm ▸ Set.mem_range_self _)
      exact w.seats.alive j)

theorem saved_after {x₁ y₁ : Ext F (Fin n → F) →ₗ[F] F}
    (d₁ : u₀.now c ρ π χ log j₀ D₀)
    (valid : ∀ i, u₀.base.legal i (D₁ i))
    (sig : Signal c ρ φ π χ x₁ y₁ Z W B)
    (ch : Change (.refl _) u₀.base D₀ D₁ B Z)
    (old : Saved A' J a₀ (x₁.comp (u₀.op D₀).toLinearMap) mk₀)
    (q : S' ⊆ S) (V : Selection p)
    (vis : ∀ i, i ∈ a₀.used V S' ↔ i ∈ Z++W ∧ i ∉ c.hidden) :
    Saved A' (J ∆ V) (a₀.restrict q) (y₁.comp (u₀.op D₁).toLinearMap) mk₀ := by
  have off : Commutes c.hidden u₀.hold := fun X m =>
    u₀.past.commute X (fun i g t => m i g (u₀.cover.below u₀.data.zone d₁.2.1 t))
  apply old.rotate q
  intro x
  simp only [Parent.op,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.trans_apply]
  rw [off _ (fun i m => ((vis i).mp m).2)]
  exact Signal.project u₀.data.off u₀.order
    (fun g => List.mem_toFinset.mp (by rw [u₀.all];exact mem_univ _)) d₁.2.1 sig
    (a₀.fresh _ _) vis ch valid _

end NR15.Root.Solo.Direct

