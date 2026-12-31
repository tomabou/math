import Rank2.Device.Indices.Sparse
import Rank2.Device.Indices.Schedule
import Rank2.OnlineLocal.Dispatch
import Rank2.OnlineLocal.Block
import Rank2.OnlineFast.Round
import Rank2.OnlineBool.Digit
import Rank2.Forest.Forecast

/-! Every threshold, offset and width in a dyadic descent.
This includes paths that reach padding rather than a live cell. -/
set_option autoImplicit false
namespace Rank2.Device.Indices
open Online

variable {n m k i h w b a x : ℕ}

/-- All branches of a descent by halving the width. The two recursive
calls keep the offset, or add one half of the old width. -/
inductive Interval (n : ℕ) : ℕ → ℕ → ℕ → Prop where
  | root : Interval n n 0 (2^n)
  | left {h b w : ℕ} : Interval n (h+1) b w → Interval n h b (w/2)
  | right {h b w : ℕ} : Interval n (h+1) b w → Interval n h (b+w/2) (w/2)

theorem Interval.ends (e : Interval n h b w) :
    w = 2^h ∧ b+w ≤ 2^n := by
  induction e with
  | root => exact ⟨rfl,by omega⟩
  | left _ ih | right _ ih =>
    rw [pow_succ] at ih
    exact ⟨by omega,by omega⟩

theorem Interval.bits (e : Interval n h b w) (hn : n+1 ≤ a) :
    b.size ≤ a ∧ w.size ≤ a ∧ (b+w/2).size ≤ a ∧ (b+w).size ≤ a := by
  have ht := e.ends.2
  have hx := Nat.size_le_size ht
  rw [Nat.size_pow] at hx
  exact ⟨(Nat.size_le_size (Nat.le_add_right b w)).trans (hx.trans hn),
    (Nat.size_le_size (Nat.le_add_left w b)).trans (hx.trans hn),
    (Nat.size_le_size (show b+w/2 ≤ b+w by omega)).trans (hx.trans hn),hx.trans hn⟩

theorem Interval.threshold (e : Interval n (h+1) b w)
    (hk : k ∈ OnlineLocal.Sparse.cuts (h+1)) :
    (b+k).size ≤ n+1 := by
  have ht := Radix.cut_lt hk
  have hb := e.ends
  exact (Nat.size_le_size (show b+k ≤ b+w by omega)).trans (e.bits le_rfl).2.2.2

theorem Interval.dispatch (e : Interval (OnlineLocal.PeelRun.width n) h b w) :
    (b+w).size ≤ n.size+2 := by
  refine (e.bits ?_).2.2.2
  rw [OnlineLocal.PeelRun.width_eq]
  have := log_size n
  omega

theorem Interval.localBlock (e : Interval (OnlineLocal.levels m) h b w) :
    (b+w).size ≤ m.size+4 := by
  refine (e.bits ?_).2.2.2
  rw [OnlineLocal.levels]
  have h := (log_size (2*m)).trans (mul_size _ _)
  rw [show (2:ℕ).size = 2 from rfl] at h
  omega

theorem Interval.bundle (e : Interval (Forest.levels m) h b w) :
    (b+w).size ≤ m.size+3 := by
  refine (e.bits ?_).2.2.2
  rw [Forest.levels]
  have := (log_size (width m)).trans (width_size _)
  omega

theorem local_boundary (m : ℕ) :
    let u := (OnlineLocal.Block.root m).val
    Interval (OnlineLocal.levels m) u.1 0 u.2 ∧
    ∀ i ≤ u.1, (OnlineLocal.Block.doubling i).val.size ≤ m.size+4 := by
  rw [OnlineLocal.Block.root_value]
  refine ⟨.root,fun i hi => ?_⟩
  rw [(OnlineLocal.Block.doubling_ok i).1]
  have h := Interval.localBlock (Interval.root (n:=OnlineLocal.levels m))
  rw [zero_add] at h
  exact (Nat.size_le_size (Nat.pow_le_pow_right (by decide) hi)).trans h

theorem ceiling (n : ℕ) :
    (OnlineFast.ceiling n).size ≤ n.size+1 ∧
    ∀ h b w, Interval (OnlineFast.depth 2 n) h b w → (b+w).size ≤ n.size+1 := by
  have h := Nat.add_le_add_right (depth_bound (by decide : 2 ≤ 2) n) 1
  rw [OnlineFast.ceiling_is,Nat.size_pow]
  exact ⟨h,fun _ _ _ e => (e.bits h).2.2.2⟩

theorem digit (s : Internal.BoolMM.Digit n) (hi : i ≤ s.1.val) :
    (OnlineBool.double i).val.size ≤ max 1 n.size := by
  refine (Nat.size_le_size (OnlineBool.double_small s hi)).trans ?_
  rcases le_total n 1 with h|h
  · rw [max_eq_left h,Nat.size_one]
    exact le_max_left ..
  rw [max_eq_right h]
  exact le_max_right ..

end Rank2.Device.Indices
