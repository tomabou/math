import Rank2.OnlineLocal.Partition
import Rank2.OnlineLocal.MeterSum
import Rank2.OnlineLocal.IterateCode
import Rank2.OnlineLocal.PairIDs
import Rank2.IndexTree.Init
import Rank2.IndexTree.List
import Rank2.Internal.PermitMulti

/-! The dyadic comparison tree is represented by a depth, a start
offset and a width. Compute the initial width by successive doubling.
Every recursive descent then uses an index halving, without consulting
a materialized tree or a stored set of keys. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Block
open Online
variable {m h b w : ℕ}

noncomputable abbrev part (m h b : ℕ) := partition (number m) h b

def doubling : ℕ → Run ℕ
  | 0 => .step 1 4
  | h+1 => chain (doubling h) fun n => .step (n+n) 4

theorem doubling_ok (h : ℕ) :
    (doubling h).val = 2^h ∧ Charge (doubling h) (20*h+4) := by
  induction h with
  | zero => exact ⟨rfl,le_rfl,rfl⟩
  | succ h ih =>
    rw [doubling]
    exact ⟨by simp [chain,Run.step,ih.1,pow_succ,Nat.mul_two],
      (Charge.chain ih.2 (Charge.step _ _)).weaken (by omega)⟩

def root (m : ℕ) : Run (ℕ × ℕ) :=
  chain (Layers.binary (2*m)) fun n =>
    chain (doubling (n+1)) fun w => .step (n+1,w) 12

theorem root_value (m : ℕ) : (root m).val = (levels m,2^levels m) := by
  simp only [root,chain,Run.step,(Layers.binary_ok _).1,(doubling_ok _).1,levels]

theorem height (m : ℕ) : levels m ≤ Sparse.levels (2*m) :=
  Nat.succ_le_succ (Nat.log_mono_right (by omega))

theorem root_cost (m : ℕ) : Charge (root m) (2*price (2*m)) := by
  unfold root
  apply Charge.weaken ((Layers.binary_ok _).2.chain ((doubling_ok _).2.chain (Charge.step _ _)))
  rw [(Layers.binary_ok _).1]
  have hh := height m
  unfold price levels at *
  omega

theorem half (hs : w = 2^(h+1)) : w/2 = 2^h := by
  rw [hs,pow_succ,Nat.mul_div_cancel _ (by decide)]

theorem right (hs : w = 2^(h+1)) : (b+w/2) = (b+2^h) := by rw [half hs]

theorem full (hs : w = 2^(h+1)) :
    part m (h+1) b = Keys.Tree.fork (part m h b) (part m h (b+w/2)) := by
  rw [right hs];rfl

theorem present (hs : w = 2^h) (i : Line m) :
    i ∈ (part m h b).keys ↔ b ≤ (number m i).val ∧ (number m i).val < b+w := by
  rw [inside,hs]

end Rank2.OnlineLocal.Block
