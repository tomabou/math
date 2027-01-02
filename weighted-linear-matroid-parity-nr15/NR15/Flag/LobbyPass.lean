import NR15.Flag.LobbyFinish
import NR15.Tier.VcMount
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
variable [NeZero n] {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
    {Y : H → FamilyOut F (Fin n)} {x y : Cabinet F} {v : Grid F}
    {B K₀ : Matrix (Fin n) (Fin n) F}
    {M₀ : (Fin n → F) →ₗ[F] (Fin n → F)}
    {G : Wedge.Form F (Fin n → F)} {m : Menu n}


variable {κ : Replace.Packet F} {M₁ : ℕ} {t : ℕ}
    {Y' : Grid F} {X : Depot F} {b : Mem ℕ} {g : Mem Bool}
    {K₁ : Matrix (Fin n) (Fin n) F} {M₁' : (Fin n → F) →ₗ[F] (Fin n → F)}

open NR53.Front.Look
variable {rows : ℕ}


open NR15.Watch
variable {P₀ : Postorder.Split.Table} {V₀ : Mem ℕ} {χ : Fin n → Bool}

theorem one_path (w : Look R x Y) (i : Fin n) (u : ∀ i, TrueDepth (piles n x i)) :
    Paths n x (hopBack x) i (elapsed x) := by
  apply Paths.along (both w u).1 (both w u).2
  refine Retained.advance (hop w i (u i)) (by omega) ?_ (fun _ => hop_pointer w i (u i))
  have g := tick_spent w i
  unfold Spent at g
  unfold piles at g ⊢
  have := abs_nonneg (leafPrice n (hopBack x) i - leafPrice n x i)
  omega

theorem paths (j : Front.Walk R x Y y) (i : Fin n) (u : ∀ i, TrueDepth (piles n x i)) :
    Paths n x y i (leftTime x) := by
  induction j with
  | stop _ e => rw [e,Nat.cast_zero];exact Paths.refl .. 
  | @step U H _ D R x y Y w _ ih =>
    have a := (one_path w i u).trans (ih (StepView.next_depth w u))
    rw [Look.spent] at a
    have := w.le
    convert a using 1
    omega

theorem pass (j : Front.Walk R x Y y) (u : ∀ i, TrueDepth (piles n x i)) (l : leftTime x ≤ M₁) :
    Prefixes.Pass n M₁ x y :=
  fun i => ⟨_,Int.ofNat_le.mpr l, paths j i u, reserved j u i⟩

theorem chart (w : NR15.Root.Slice.Raw n χ κ P₀ V₀)
    (z : Middle.Proper n x)
    (u : ∀ i : Fin n, Glass.Slots κ i.val (piles n x i) (currentPin n x i).val (f i).val) :
    Charted n κ χ x := by
  refine ⟨w.tape,?_⟩
  intro i
  have r : pinOf x i = (currentPin n x i).val := z i
  have p : pointed x i.val 0 = (f i).val := by
    change savedName (piles n x i) (pinOf x i) 0 = _
    rw [r]
    exact (u i).base
  rw [r,p]
  exact u i

end NR15.Flag.Lobby
