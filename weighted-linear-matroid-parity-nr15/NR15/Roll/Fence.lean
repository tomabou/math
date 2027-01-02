import NR15.Roll.BlastPay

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


def Fits (C : Fin n → Finset ℕ) (j : ℕ) (v : Fin n → F) :=
  ∀ i : Fin n, j ∉ C i → v i = 0

def Covered (C : Fin n → Finset ℕ) (q : ℕ) (Y : Grid F) :=
  ∀ j < q, Fits C j (fun i => Y i.val j)

def Fence (κ : Replace.Packet F) (C : Fin n → Finset ℕ) (w : ℕ) :=
  ∀ k < κ.1, ∀ i ∈ Old.area n κ k, ∀ j ∈ Old.area n κ k, C i = C j ∧ (C i).card ≤ w

def Straight (n : ℕ) [NeZero n] (κ : Replace.Packet F) :=
  ∀ k < κ.1, Proper n 0 κ k

theorem Fence.step (h : Fence κ C w) (p : Straight n κ) (u : k < κ.1) (a : Fits C q v) :
    Fits C q (Reel.step n κ k *ᵥ v) := by
  intro i t
  rw [Reel.step,change_vector,a i t]
  by_cases z : Old.delta n κ k i = 0
  · rw [z,zero_mul,add_zero]
  have e := h k u i ((p k u).inside i z) _ (p k u).pivot
  rw [a _ (by rwa [← e.1]),mul_zero,add_zero]

theorem Fence.chain (h : Fence κ C w) (p : Straight n κ) (P : ℕ → Prop)
    (u : k ≤ κ.1) (a : Fits C q v) :
    Fits C q (Filtered.chain (Reel.step n κ) P k *ᵥ v) := by
  induction k generalizing v with
  | zero => simpa [Filtered.chain] using a
  | succ k ih =>
    by_cases z : P k
    · rw [Filtered.taken z,← Matrix.mulVec_mulVec]
      exact ih (Nat.le_of_succ_le u) (h.step p u a)
    rw [Filtered.skipped z]
    exact ih (Nat.le_of_succ_le u) a

theorem Fence.after (h : Fence κ C w) (p : Straight n κ)
    (u : k < κ.1) (a : Covered C q Y) :
    Covered C q (blast n q κ k Y) := by
  intro j b
  rw [turned (p k u) u b]
  exact h.step p u (a j b)

omit [NeZero n] in
theorem live_card (n : ℕ) (x : Mem F) :
    count (live n x) = #((range n).filter (fun j => x j ≠ 0)) := by
  refine (built _ _).size.trans (congrArg Finset.card ?_)
  apply filter_congr
  intro i t
  exact live_hit (x:=x) (mem_range.mp t)

theorem Fence.width (h : Fence κ C w) (p : Straight n κ)
    (u : k < κ.1) (a : Covered C q Y) :
    count (active q κ k Y) ≤ w := by
  rw [active,live_card,(p k u).point_eq]
  refine le_trans (card_le_card ?_) (h k u _ (p k u).pivot _ (p k u).pivot).2
  intro j r
  obtain ⟨z,v⟩ := mem_filter.mp r
  exact by_contra fun b => v (a j (mem_range.mp z) _ b)


end NR15.Scatter
