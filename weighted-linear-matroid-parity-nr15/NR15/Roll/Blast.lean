import NR15.Roll.Scatter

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


def nz (n : ℕ) (x : Mem F) : Mem Bool := tab false n (fun j => decide (x j ≠ 0))
def live (n : ℕ) (x : Mem F) := build (nz n x) n

def entries (n : ℕ) (κ : Replace.Packet F) (k : ℕ) := tab 0 n (Spur.raw κ k)
def altered (n : ℕ) (κ : Replace.Packet F) (k : ℕ) := live n (entries n κ k)
def active (q : ℕ) (κ : Replace.Packet F) (k : ℕ) (Y : Grid F) := live q (Y (point κ k))

def paint (Z : Grid F) (d j : Directory) (x y : Mem F) : Grid F :=
  place d Z fun i => place j (Z i) fun k => Z i k + x i * y k

def blast (n q : ℕ) (κ : Replace.Packet F) (k : ℕ) (Y : Grid F) : Grid F :=
  paint Y (altered n κ k) (active q κ k Y) (entries n κ k) (Y (point κ k))

omit [NeZero n] in
theorem live_hit {x : Mem F} {i : ℕ} (w : i < n) : mask (live n x) i = true ↔ x i ≠ 0 := by
  change nz n x i = true ↔ _
  rw [nz,tab_in _ _ w,decide_eq_true_eq]

omit [NeZero n] in
theorem paint_ok {x y : Mem F} {i j : ℕ} (r : i < n) (c : j < q) :
    paint Y (live n x) (live q y) x y i j = Y i j + x i * y j := by
  have h₁ : Compact.Runs (live n x) n := built _ _
  have h₂ : Compact.Runs (live q y) q := built _ _
  rw [paint,value _ _ _ _ h₁ r]
  by_cases h : x i = 0
  · rw [ite_eq_right (mt (live_hit r).mp (not_not.mpr h)),h,zero_mul,add_zero]
  rw [ite_eq_left ((live_hit r).mpr h),value _ _ _ _ h₂ c]
  by_cases g : y j = 0
  · rw [ite_eq_right (mt (live_hit c).mp (not_not.mpr g)),g,mul_zero,add_zero]
  rw [ite_eq_left ((live_hit c).mpr g)]

theorem blast_ok (p : Proper n d κ k) (e : k < κ.1) (i : Fin n) {j : ℕ} (a : j < q) :
    blast n q κ k Y i.val j = Y i.val j + Old.delta n κ k i * Y (Old.pin n κ k).val j := by
  unfold blast altered active
  rw [paint_ok i.isLt a,entries,tab_in _ _ i.isLt,p.raw_eq e,p.point_eq]

theorem turned (p : Proper n d κ k) (e : k < κ.1) {j : ℕ} (a : j < q) :
    (fun i : Fin n => blast n q κ k Y i.val j) =
      Reel.step n κ k *ᵥ (fun i => Y i.val j) := by
  ext l
  rw [blast_ok p e l a,Reel.step,changeAt,Matrix.add_mulVec,Matrix.one_mulVec,
    Matrix.vecMulVec_mulVec]
  simp [smul_eq_mul,mul_comm]


end NR15.Scatter
