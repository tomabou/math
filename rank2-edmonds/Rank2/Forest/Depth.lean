import Rank2.Forest.Regroup

/-!
# Paying by logarithmic growth of the owning tree
Every vertex whose current component is at least twice as large as
its old component has crossed an integer logarithm. We charge all
crossings, which avoids keeping an intermediate history of the merges.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Charge
open scoped Classical

variable {m p : ℕ} {Y Z : Memory m p} {f : Y.nodes → Z.nodes}
    {i : Y.nodes} {j : Z.nodes} {v : Fin m}

theorem Memory.at_level (hi : Y.forest.set i v = true) :
    Y.level v = Nat.log 2 (count (Y.forest.set i)) := by
  rw [Memory.level,dite_eq_left (Y.cover.inside _ _ hi),
    Y.cover.unique (Y.cover.owner_mem ..) hi]

theorem Memory.level_le (Y : Memory m p) (v : Fin m) : Y.level v ≤ Nat.log 2 m := by
  unfold level
  split
  · exact Nat.log_mono_right (Charge.count_le _)
  · exact Nat.zero_le _

def rise (Y Z : Memory m p) (v : Fin m) : Bool := decide (Y.level v < Z.level v)

theorem double_rise (hi : Y.forest.set i v = true) (hj : Z.forest.set j v = true)
    (h : 2*count (Y.forest.set i) ≤ count (Z.forest.set j)) :
    rise Y Z v = true := by
  unfold rise
  apply decide_eq_true
  rw [Memory.at_level hi,Memory.at_level hj]
  rw [Nat.mul_comm] at h
  have e : Nat.log 2 (count (Y.forest.set i)*2) ≤ Nat.log 2 (count (Z.forest.set j)) :=
    Nat.log_mono_right h
  have hn : 0 < count (Y.forest.set i) :=
    Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  rw [Nat.log_mul_base Nat.one_lt_two hn.ne'] at e
  exact e

theorem Charge.Carries.level (h : Carries Y.forest Z.forest f) (v : Fin m) :
    Y.level v ≤ Z.level v := by
  by_cases hv : Y.forest.active v = true
  · obtain ⟨i,hi⟩ := Y.cover.cover _ hv
    rw [Memory.at_level hi,Memory.at_level (h.move _ _ hi)]
    exact Nat.log_mono_right (by rw [active_change (h.move i)]; exact Nat.le_add_right _ _)
  simp [Memory.level,hv]

def credit (Y : Memory m p) := ∑ v, (Nat.log 2 m - Y.level v)

theorem Charge.Carries.credit (h : Carries Y.forest Z.forest f) :
    Forest.credit Z + number (rise Y Z) ≤ Forest.credit Y := by
  rw [Forest.credit,Forest.credit,←sum_unit,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  have hu := h.level v
  have hm := Z.level_le v
  by_cases he : Y.level v < Z.level v
  · simp only [rise,he,decide_true,unit,↓reduceIte]
    omega
  · simp only [rise,he,decide_false,unit,↓reduceIte,Bool.false_eq_true]
    omega

def drop (Y Z : Memory m p) := Y.potential - Z.potential

structure Account (Y Z : Memory m p) (f : Y.nodes → Z.nodes) (jobs bans : ℕ) : Prop where
  carry : Carries Y.forest Z.forest f
  jobs : ∃ n, jobs ≤ n ∧ number (lost f) ≤ n ∧
    Transition (Y.cover.counts Y.frozen) (Z.cover.counts Z.frozen)
      (added Y Z) (merged Y Z) n bans

variable {w t : ℕ}

theorem Account.balance (h : Account Y Z f w t) :
    Z.potential + added Y Z + merged Y Z + max w (number (lost f)) + t + number (rise Y Z)
      ≤ Y.potential := by
  obtain ⟨n,hw,hl,ht⟩ := h.jobs
  have h₁ := h.carry.credit
  have h₂ := ht.credit
  change potential (Z.cover.counts Z.frozen) + credit Z + _ + _ + _ + _ + _ ≤
    potential (Y.cover.counts Y.frozen) + credit Y
  omega

theorem Account.cost (h : Account Y Z f w t) :
    added Y Z + merged Y Z + max w (number (lost f)) + t + number (rise Y Z) ≤ drop Y Z := by
  have := h.balance
  unfold drop
  omega

theorem Account.decreases (h : Account Y Z f w t) : Z.potential ≤ Y.potential := by
  have := h.balance
  omega

theorem Account.growth (h : Account Y Z f w t) :
    number (growing f) ≤ 2*drop Y Z := by
  have := h.cost
  apply (growth_bound h.carry).trans
  omega

end Rank2.Forest
