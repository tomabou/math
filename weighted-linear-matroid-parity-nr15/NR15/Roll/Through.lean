import NR15.Roll.Fence

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Scatter

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur NR15.Compact
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {m : Mem Bool} {Y : Grid F}
  {ι : Type*} {S U : ι → ℝ}
  {n₀ q₀ k₀ H₀ N₀ M₀ : ι → ℕ} {g₀ : ι → Mem Bool}
  {f : ι → Replace.Packet F} {X : ι → Grid F}

variable {C : Fin n → Finset ℕ} {w : ℕ} {v : Fin n → F}


def stage (n q : ℕ) (κ : Replace.Packet F) (Y : Grid F) :=
  scan Y (fun t => blast n q κ (Height.pos true κ.1 t))

def applyAll (n q : ℕ) (κ : Replace.Packet F) (Y : Grid F) :=
  stage n q κ Y κ.1

theorem Fence.stage_ok (h : Fence κ C w) (p : Straight n κ)
    (a : Covered C q Y) (u : k ≤ κ.1) :
    Covered C q (stage n q κ Y k) := by
  induction k with
  | zero => exact a
  | succ k ih => exact h.after p (Height.pos_lt _ u) (ih (Nat.le_of_succ_le u))

theorem final (p : Straight n κ) {j : ℕ} (e : j < q) (Y : Grid F) :
    (fun i : Fin n => applyAll n q κ Y i.val j) =
      series (Reel.step n κ) κ.1 *ᵥ (fun i => Y i.val j) := by
  let R := stage n q κ Y
  have g (k : ℕ) (u : k ≤ κ.1) :
      (fun i : Fin n => R κ.1 i.val j) =
        series (Reel.step n κ) k *ᵥ (fun i => R (κ.1-k) i.val j) := by
    induction k with
    | zero => rw [show series (Reel.step n κ) 0 = 1 from rfl,one_mulVec,Nat.sub_zero]
    | succ k ih =>
      have t : Height.pos true κ.1 (κ.1-(k+1)) = k := by
        change κ.1-(κ.1-(k+1)+1) = k
        omega
      rw [series_step,← mulVec_mulVec,ih (Nat.le_of_succ_le u),← turned (p k u) u e]
      rw [show κ.1-k = κ.1-(k+1)+1 by omega]
      simp only [R,stage,scan,t]
  have z := g κ.1 le_rfl
  rw [Nat.sub_self] at z
  exact z

def fee (n q w : ℕ) (κ : Replace.Packet F) (k : ℕ) :=
  n + q + 1 + count (altered n κ k)*(w+1)

theorem changed_le (p : Straight n κ) (e : k < κ.1) :
    count (altered n κ k) ≤ ∑ i : Fin n, if i ∈ Old.area n κ k then 1 else 0 := by
  rw [altered,live_card,card_filter,← Fin.sum_univ_eq_sum_range]
  apply sum_le_sum
  intro i _
  split
  · next a =>
      rw [entries,tab_in _ _ i.isLt,(p k e).raw_eq e] at a
      exact le_of_eq (ite_eq_left ((p k e).inside _ a)).symm
  exact Nat.zero_le _

open NR15.Root
theorem total (p : Straight n κ) (e : ∀ i : Fin n, (Perch.stack κ i).card ≤ l) :
    ∑ j ∈ range κ.1, fee n q w κ (Height.pos true κ.1 j)
      ≤ κ.1*(n+q+1)+n*l*(w+1) := by
  rw [Spur.rotate]
  have t : ∑ k ∈ range κ.1, count (altered n κ k) ≤ n*l := by
    apply le_trans (sum_le_sum (fun k z => changed_le p (mem_range.mp z)))
    rw [sum_comm]
    calc
      _ ≤ ∑ _i : Fin n, l := sum_le_sum fun i _ => by simpa only [Perch.stack,card_filter] using e i
      _ = n*l := by simp
  unfold fee
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,← Finset.sum_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right (w+1) t) _



end NR15.Scatter
