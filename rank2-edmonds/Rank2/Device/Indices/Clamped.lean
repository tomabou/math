import Rank2.Device.Indices.Widths
import Rank2.OnlineBatch.ReadBits

/-! The long label scans in the large-gap algorithm use saturated
repetition. The bit bound depends on the input register, not the
unary length of the comparison chain. -/
set_option autoImplicit false
namespace Rank2.Device.Indices
open Online

theorem scan_cost_size {w n : ℕ} (h : w ≤ 96*n+32) :
    w.size ≤ n.size+7 := by
  rw [Nat.size_le,pow_add,show 2^7 = 128 from rfl]
  have := Nat.lt_size_self n
  omega

theorem cap_size (x b i : ℕ) :
    (capOnes (x-b) i).val ≤ x-b ∧
    let v := (capOnes (x-b) i).val
    (v+v+1).size ≤ x.size+1 := by
  have h : (capOnes (x-b) i).val ≤ x-b := by
    rw [capOnes_run]
    exact min_le_left ..
  refine ⟨h,?_⟩
  dsimp only
  rw [Nat.size_le,pow_succ]
  have := Nat.lt_size_self x
  omega

/-- All the per-step values of the actual recurrence `capOnes`,
including its intermediate unsaturated candidate. -/
theorem clamped_steps (n b x : ℕ) :
    ∀ i ≤ n,
      let v := capOnes (x-b) i
      i.size ≤ n.size ∧ (x-b).size ≤ x.size ∧
      v.val.size ≤ x.size ∧ (v.val+v.val).size ≤ x.size+1 ∧
      (v.val+v.val+1).size ≤ x.size+1 ∧ v.work.size ≤ n.size+7 := by
  intro i hi
  have h := cap_size x b i
  refine ⟨Nat.size_le_size hi,Nat.size_le_size (Nat.sub_le _ _),
    Nat.size_le_size (h.1.trans (Nat.sub_le _ _)),
    (Nat.size_le_size (Nat.le_succ _)).trans h.2,h.2,?_⟩
  apply scan_cost_size
  rw [capOnes_run]
  change 96*i+8 ≤ _
  omega

theorem clamped (n b x : ℕ) :
    (readClamped n b x).val.1.size ≤ max b.size x.size ∧
    (readClamped n b x).val.2 = x ∧
    (readClamped n b x).work.size ≤ n.size+7 ∧
    (readClamped n b x).peak = 0 := by
  refine ⟨?_,rfl,scan_cost_size ?_,rfl⟩
  · have h := (cap_size x b n).1
    change (b+(capOnes (x-b) n).val).size ≤ _
    rcases le_total b x with hb|hx
    · exact (Nat.size_le_size (show b+(capOnes (x-b) n).val ≤ x by omega)).trans
        (le_max_right ..)
    · exact (Nat.size_le_size (show b+(capOnes (x-b) n).val ≤ b by omega)).trans
        (le_max_left ..)
  · rw [clamped_run]
    exact le_rfl

/-- Exact equality including work and peak with the former
branch-by-branch physical tariff. -/
theorem runtime {K : Type} [Field K] [DecidableEq K]
    {c : ℕ} (n b x : ℕ) (hc : 3 ≤ c) (h : K → ℕ) :
    (Online.EF.readBits n b hc).run h x =
      .step (b + min (x-b) (2^n-1), x) (96*n+32) :=
  clamped_run n b x

end Rank2.Device.Indices
