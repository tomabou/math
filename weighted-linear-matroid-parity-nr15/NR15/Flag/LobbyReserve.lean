import NR15.Flag.LobbyRelease
import NR15.Tier.RnReserve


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

open Glass
def allowance (κ : Replace.Packet F) (i : ℕ) : ℕ :=
  ∑ k ∈ range κ.1, if has κ i k then (κ.2.1.2 k).2.2.2.1.toNat else 0

def Margin (c : Upper (Fin n)) (κ : Replace.Packet F) (M : ℕ) : Prop :=
  ∀ l α, c.Site l α → ∃ i ∈ α.zone, (M:ℤ) < l + allowance κ i.val

theorem height_sum (p : Pile F) :
    Repair.length p = ∑ k ∈ range (p.2.1+1), heightAt p k := by
  have b : heightAt p p.2.1 = p.1 := ite_eq_left rfl
  rw [Repair.length,sum_range_succ,b,add_comm]
  congr 1
  apply sum_congr rfl
  intro i h
  rw [heightAt,ite_eq_right (mem_range.mp h).ne]

theorem slots_allowance {κ : Replace.Packet F} {i u b : ℕ} {p : Pile F}
    (v : Slots κ i p u b) : Repair.length p = allowance κ i := by
  have t (l : ℕ) (e : l ≤ κ.1) :
      ∑ k ∈ range (depth κ i l + 1), heightAt p k =
      ∑ k ∈ range l, if has κ i k then (κ.2.1.2 k).2.2.2.1.toNat else 0 := by
    induction l with
    | zero => simp [Glass.depth,v.empty]
    | succ l ih =>
      rw [sum_range_succ (n:=l),depth_succ]
      by_cases h : has κ i l = true
      · rw [ite_eq_left h,ite_eq_left h,sum_range_succ,v.length l e h,ih (Nat.le_of_succ_le e)]
      rw [ite_eq_right h,ite_eq_right h,add_zero,add_zero,ih (Nat.le_of_succ_le e)]
  rw [height_sum,v.size]
  exact t _ le_rfl

theorem reserved (j : Front.Walk R x Y y)
    (dep : ∀ i, TrueDepth (piles n x i)) (i : Fin n) :
    Reserved i x y (leftTime x) := by
  induction j with
  | stop _ e => simp [Veil.Reserved,Veil.Reserve,e]
  | step w _ ih =>
    have b := ih (StepView.next_depth w dep)
    have l := Reserve.trans (tick_reserve w i (dep i)) b
    apply Reserve.mono l
    rw [Look.spent]
    have := w.le
    omega

end NR15.Flag.Lobby
