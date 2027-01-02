import NR15.Flag.RefitMix
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Refit
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset NR15.Run NR15.Flag.Glass NR15.Root NR15.Reel NR15.Filtered
open NR53.Branched NR53.Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {κ : Replace.Packet F} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
    {n i j k b t l N H M : ℕ} {d : Fin n → ℕ} {μ : Fin n → Prop}
    {χ : Fin n → Bool} {m r : Mem Bool} {q : Mem ℕ}
    {ι : Type*} {T U : ι → ℝ} {δ : ℝ}


open NR53.Contacts.Remap

variable {a₀ : ι → Replace.Packet F} {D₀ : ι → Postorder.Split.Table} {p₁ : ι → Mem ℕ}
    {n₀ N₀ H₀ M₀ : ι → ℕ} {r₀ m₀ : ι → Mem Bool} {q₀ : ι → Mem ℕ}
    {e : Bool} {V : Grid F} {K : Matrix (Fin n) (Fin n) F}

open NR15.Spur

open NR53.Wedge.Spin.Fold NR53.Branched.Rescan.Period
variable {φ : Fin n → Fin n} {u : Map F} {Q R : ℕ} {Q₀ R₀ : ι → ℕ}

theorem enum_le (r : Mem Bool) (n : ℕ) : (enumerate r n).1 ≤ Compact.Size r n := by
  have a := enumerate_spec r n
  rw [← card_range (enumerate r n).1]
  exact card_le_card_of_injOn (enumerate r n).2
    (fun i h => let v := a.valid i (mem_range.mp h);mem_filter.mpr ⟨mem_range.mpr v.1,v.2⟩)
    (fun i v j w => a.inject i (mem_range.mp v) j (mem_range.mp w))

theorem mix_cost (x : Compact.Size r n ≤ H*H) (h : n ≤ N) (V : Grid F) :
    Reduce.Peel.area (n,r,V) ≤ setup N H := by
  have b : (((enumerate r n).1:ℝ)+1) ≤ ((H*H+1:ℕ):ℝ) := by
    rw [Nat.cast_add_one]
    exact add_le_add_left (Nat.cast_le.mpr ((enum_le r n).trans x)) _
  have c : ((n:ℝ)+1) ≤ Merge.price (2*N) := by
    rw [← Nat.cast_add_one]
    exact (Nat.cast_le.mpr (show n+1 ≤ 2*N+2 by omega)).trans
      (le_mul_of_one_le_right (by positivity) (by simp))
  exact mul_le_mul b c (show (0:ℝ) ≤ (n:ℝ)+1 by positivity) (Nat.cast_nonneg _)

def before (n H M : ℕ) (r : Mem Bool) (κ : Replace.Packet F)
    (D : Postorder.Split.Table) (p₀ q : Mem ℕ) (m : Mem Bool) (V : Grid F) :=
  near n H M r κ D p₀ q m true (Match.guided n H r κ D p₀ m true V)

def after (n H M : ℕ) (r : Mem Bool) (κ : Replace.Packet F)
    (D : Postorder.Split.Table) (p₀ q : Mem ℕ) (m : Mem Bool) (V : Grid F) :=
  Match.guided n H r κ D p₀ m false (near n H M r κ D p₀ q m false V)

variable [NeZero n]

theorem Probe.before (a : Probe n N H M r κ D p₀ d μ q m)
    (b : Match.Calm n N H R Q r κ D p₀ μ m)
    (v : Match.Lined (fun i => r i.val) K V) :
    Match.Lined (fun i => r i.val)
      (Repair.transport (chain (Reel.step n κ) (Near κ d μ) κ.1)
        (Repair.transport (chain (Reel.step n κ) (Reel.flagged κ μ) κ.1) K))
      (Refit.before n H M r κ D p₀ q m V) := by
  have j := b.moved (e:=true) v
  rw [show Shoal.charged κ μ = chain (Reel.step n κ) (Reel.flagged κ μ) κ.1 by
    simp only [Shoal.charged,Reel.marked,Nat.zero_add]] at j
  exact a.moved (e:=true) j

theorem Probe.after (a : Probe n N H M r κ D p₀ d μ q m)
    (b : Match.Calm n N H R Q r κ D p₀ μ m)
    (v : Match.Lined (fun i => r i.val) K V) :
    Match.Lined (fun i => r i.val)
      (Repair.transport (chain (Reel.step n κ) (Reel.flagged κ μ) κ.1)⁻¹
        (Repair.transport (chain (Reel.step n κ) (Near κ d μ) κ.1)⁻¹ K))
      (Refit.after n H M r κ D p₀ q m V) := by
  have j := b.moved (e:=false) (a.moved (e:=false) v)
  rw [show Shoal.charged κ μ = chain (Reel.step n κ) (Reel.flagged κ μ) κ.1 by
    simp only [Shoal.charged,Reel.marked,Nat.zero_add]] at j
  exact j

end NR15.Flag.Refit
