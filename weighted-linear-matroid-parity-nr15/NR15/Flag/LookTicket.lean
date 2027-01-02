import NR15.Flag.LookShift
import NR15.Flag.LobbyPeer
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
noncomputable section
namespace NR15.Flag.Lookahead
open NR53 NR53.Branched NR53.Branched.Refill NR53.Repair NR53.Repair.Actual
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Nested
open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Deferred.Ledger.Columns
open NR53.Phys NR53.Phys.Bands NR53.Front
open NR15.Root NR15.Root.Weave NR15.Root.Slice NR15.Root.Tidy
open Matrix Finset Skew Module
open scoped Classical symmDiff
open NR15.Flag.Tail NR15.Marks NR15.Root.Solo.Relaunch
open NR15.Flag.Lobby NR53.Repair.Actual.Middle.Veil Pinnacle.Express
open NR15.Root.Mid NR15.Root.Tilt
open NR15.Root.Cargo NR53.Wedge.Spin.Deferred.Ledger.Masks
open NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette
open NR53.Wedge.Recover Agenda
variable {F : Type} [Field F] [DecidableEq F] {n k l o N H b M : ℕ}
  {c d : Upper (Fin n)} {μ ν : Replace.Packet F}
  {i j : Fin n} {L Λ Ξ : Set (Fin n)} {gate gate₀ : Set (Fin n) → Prop}
  {x x' a : ℕ} {g u v : Part F n}
  {p r : ℕ} {S S₀ : Selection r} {sub : S ⊆ S₀}
  {t₀ : Reprice.Task (Ordinary.Name p S₀) n}
  {leg : Layout p S n} {J K X Z Y : Selection p}
  {z m y j' : Mem Bool} {e : Fin n ≃ Fin n}

variable [NeZero n] {t T : ℕ} {j₀ z' : Mem Bool}

/-- Supports to be charged are the earlier changed pairs.  In particular they
contain both ends of every pair, even when only one slot tests the signal. -/
theorem Prior.closed (s : Prior N H k t leg v X J Y gate) :
    ∀ L, gate L → ∀ i ∈ L, i ∈ axes leg X J →
    localPeer leg v.shape i ∈ axes leg X J := by
  rintro L _ _ _ ⟨r,z,b,rfl⟩
  have h := (s.visible (show leg.leg (r,b) ∈ axes leg X J from ⟨r,z,b,rfl⟩)).2
  rw [localPeer,ite_eq_right h,Layout.peer_leg]
  exact ⟨r,z,!b,rfl⟩

theorem Prior.dk (s : Prior N H k t leg v X J Y gate) :
    (axes leg X J).toFinset.card ≤ 2*distance X J := axes_card .. 

theorem Prior.test (s : Prior N H k t leg v X J Y gate) :
    ∀ L, gate L → (∃ i ∈ L, i ∈ axes leg X J) → gate L := fun _ h _ => h

theorem Prior.charge (s : Prior N H k t leg v X J Y gate) :
    ∀ i ∈ axes leg X J, i ∈ Pinnacle.outside v.shape → due n v.chart gate i ≤ t :=
  fun _ q _ => s.past _ q

theorem Prior.checked (s : Prior N H k t (layout t₀) v X J Y gate)
    (h : oldMark p z = Z) (q : oldMark p z' = align Y Z (select T X J Z)) :
    Checked t₀ v.shape z z' (axes (layout t₀) X J) ∧
      Observe Y (oldMark p z) (oldMark p z') := by
  refine ⟨?_,?_⟩
  · intro j hj b
    rw [h,q] at hj
    have d := select_sub (listed hj)
    rw [change_eq] at d
    have u : (layout t₀).leg (j,b) ∈ axes (layout t₀) X J := ⟨j,d,b,rfl⟩
    exact ⟨u,s.visible u⟩
  rw [h,q]
  exact observe_align ..

theorem Prior.inspected (s : Prior N H k t (layout t₀) v X J Y gate)
    (T : ℕ) (mx : oldMark p m = X) (jj : oldMark p j₀ = J) :
    Checked t₀ v.shape z (inspect p T m j₀ z) (axes (layout t₀) X J) ∧
      Observe Y (oldMark p z) (oldMark p (inspect p T m j₀ z)) :=
  s.checked rfl (inspect_eq s.stable mx jj rfl)

theorem Prior.large (s : Prior N H k t leg v X J Y gate)
    {k₁ : ℕ} (h : t ≤ k₁) : Prior N H k k₁ leg v X J Y gate :=
  ⟨s.stable,s.visible,s.down,s.free,s.heard,fun i q => (s.past i q).trans h⟩

end NR15.Flag.Lookahead

