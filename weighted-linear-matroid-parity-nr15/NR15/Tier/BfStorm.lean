import NR15.Tier.BeStorm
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


theorem peer_region (v : α.Pairs (mates a₀)) (i : Fin n) (h : i ∈ α.zone) :
    a₀.peer i ∈ α.zone := by
  induction α with
  | void => exact h.elim
  | pair j k =>
    obtain ⟨k,b,rfl,rfl⟩ := (show mates a₀ j k from v)
    rcases h with rfl|rfl
    · rw [Layout.peer_leg];exact .inr rfl
    rw [Layout.peer_leg,Bool.not_not];exact .inl rfl
  | merge _ _ a b => exact h.elim (fun w => .inl (a v.1 w)) (fun w => .inr (b v.2 w))
  | stretchBy _ _ t => exact t v h

theorem peer_hidden (v : c.full.Pairs (mates a₀)) (i : Fin n) (h : i ∈ c.hidden) :
    a₀.peer i ∈ c.hidden := by
  induction c with
  | real => exact h.elim
  | cut _ α => exact peer_region (α:=α) v i h
  | merge _ _ a b => exact h.elim (fun w => .inl (a v.1 w)) (fun w => .inr (b v.2 w))
  | rise _ _ t => exact t v h

theorem peer_involution (a : Branched.Layout p S n) (i : Fin n) : a.peer (a.peer i) = i := by
  by_cases h : i ∈ Set.range a.leg
  · obtain ⟨⟨k,b⟩,rfl⟩ := h
    rw [Layout.peer_leg,Layout.peer_leg,Bool.not_not]
  rw [Layout.peer_other h,Layout.peer_other h]

theorem local_involution (v : c.full.Pairs (mates a₀)) (i : Fin n) :
    localPeer a₀ c (localPeer a₀ c i) = i := by
  unfold localPeer
  by_cases h : i ∈ c.hidden
  · rw [ite_eq_left h,ite_eq_left h]
  have b : a₀.peer i ∉ c.hidden := fun r => h ((peer_involution a₀ i) ▸ peer_hidden v _ r)
  rw [ite_eq_right h,ite_eq_right b,peer_involution]

variable (t' : Docket a₀ c f (localPeer a₀ c) π σ d x V names flags F₁
    ξ₀ P₀ A₁ B ζ P₁ E q P₂ A₂ C)
include t'

theorem legal : BasisMove a₀ (axisChange (localPeer a₀ c) (Observed.stack n x).2.1) := by
  refine ⟨t'.served.shaved.unit,fun i j h => ?_⟩
  by_cases b : i = j
  · exact .inl b
  have z := axis_support h b
  rw [localPeer] at z
  split at z
  · exact (.inl z)
  by_cases m : i ∈ Set.range a₀.leg
  · obtain ⟨⟨k,r⟩,rfl⟩ := m
    rw [Layout.peer_leg] at z
    exact .inr ⟨k,r,!r,rfl,z.symm⟩
  rw [Layout.peer_other m] at z
  exact .inl z

theorem still (v : c.full.Pairs (mates a₀)) :
    QuietOn c.hidden (axisChange (localPeer a₀ c) (Observed.stack n x).2.1) := by
  intro i hi j
  have h := (t'.served.shaved.fixed i (by rwa [t'.hidden])).1
  have row (k : Fin n) : axisChange (localPeer a₀ c) (Observed.stack n x).2.1 i k =
      (1 : Matrix (Fin n) (Fin n) F) i k := by
    simp [axisChange,Gauge.byPair,h,axis,Pi.single_apply,Matrix.one_apply,eq_comm]
  refine ⟨row _,?_⟩
  by_cases e : j = i
  · subst j;exact row _
  rw [Matrix.one_apply,ite_eq_right e]
  by_contra r
  apply e
  rw [← local_involution v j,axis_support r e,localPeer,ite_eq_left hi]

end NR15.Root.Solo.Relaunch
