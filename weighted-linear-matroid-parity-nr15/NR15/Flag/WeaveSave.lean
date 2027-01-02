import NR15.Flag.WeavePass
/-! At a cut, the current and closed names together are precisely
the union of the attached packets up to that cut. The valuation
of each such name is its last occurrence in those packets. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Weave
open NR53 NR15.Run NR15.Flag.Numerical NR15.Flag.Ordered Finset
open NR15.Flag.Aux.Pulse NR15.Flag.Aux.Crossing NR15.Flag.Ordered.Bundle
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t r h : ℕ} {back c : Bool} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {d : Mem (Event F)} {X : Mem Bundle.Packet} {z w : Mem ℕ}

def saved (X : Mem Bundle.Packet) (c : Bool) (t : ℕ) :=
  (range (t+1)).biUnion fun i => pool (X i) c

theorem mem_saved :
    j ∈ saved X c t ↔ ∃ i ≤ t, j ∈ support (X i) c := by simp [saved,support]

theorem saved_at (h : i ≤ t) : support (X i) c ⊆ ↑(saved X c t) :=
  fun _ p => mem_saved.mpr ⟨i,h,p⟩

theorem saved_step : saved X c (t+1) = saved X c t ∪ pool (X (t+1)) c := by
  rw [saved,range_add_one,biUnion_insert,union_comm]
  rfl

theorem saved_zero : saved X c 0 = pool (X 0) c := by
  simp [saved]

namespace Track
variable (a : Track d c n X z w)
include a

theorem saved_low (u : t ≤ n) (p : j ∈ saved X c t) : j < z t := by
  obtain ⟨i,v,e⟩ := mem_saved.mp p
  exact (a.old _ (v.trans u) _ e).trans_le (a.rising v u)

theorem overlap (u : t < n) (p : j ∈ saved X c t) (q : j ∈ support (X (t+1)) c) :
    j ∈ support (X t) c := a.prior u q (a.saved_low u.le p)

theorem size (u : t ≤ n) : #(saved X c t) ≤ limit X c w 0 t := by
  induction t with
  | zero => simp [saved_zero,limit]
  | succ i ih =>
    have e : saved X c (i+1) ⊆ saved X c i ∪ Bundle.fresh (X (i+1)) c (z i) := by
      rw [saved_step]
      refine union_subset (subset_union_left) ?_
      intro j h
      by_cases l : j < z i
      · exact mem_union_left _ (saved_at le_rfl (a.prior u h l))
      exact mem_union_right _ (mem_filter.mpr ⟨h,le_of_not_gt l⟩)
    rw [limit,sum_range_succ,Nat.zero_add i,← add_assoc]
    exact (card_le_card e).trans ((card_union_le ..).trans
      (Nat.add_le_add (ih (by omega)) (a.step _ u).bill.made))

theorem final_at (u : t ≤ n) (p : j ∈ saved X c t) :
    ∃! i, (i = t ∧ j ∈ support (X t) c) ∨ i < t ∧ j ∈ closed X c i := by
  have e (i : ℕ) (h : (i=t ∧ j ∈ support (X t) c) ∨ i<t ∧ j ∈ closed X c i) :
      i ≤ t ∧ j ∈ support (X i) c ∧ ∀ m, i < m → m ≤ t → j ∉ support (X m) c := by
    rcases h with ⟨rfl,g⟩|⟨l,m⟩
    · exact ⟨le_rfl,g,fun _ r s => (r.not_ge s).elim⟩
    exact ⟨l.le,m.1,fun _ h v y => Set.disjoint_left.mp (a.spent h (v.trans u)) y m⟩
  have h : ∃ i, (i=t ∧ j ∈ support (X t) c) ∨ i<t ∧ j ∈ closed X c i := by
    let b := (range (t+1)).filter fun i => j ∈ support (X i) c
    obtain ⟨k,m,w⟩ := mem_saved.mp p
    obtain ⟨i,x,f⟩ := exists_max_image b id ⟨k,mem_filter.mpr ⟨mem_range.mpr (by omega),w⟩⟩
    obtain ⟨y,z⟩ := mem_filter.mp x
    rcases (Nat.le_of_lt_succ (mem_range.mp y)).eq_or_lt with rfl|l
    · exact ⟨i,Or.inl ⟨rfl,z⟩⟩
    exact ⟨i,Or.inr ⟨l,z,fun v => (Nat.not_succ_le_self i)
      (f _ (mem_filter.mpr ⟨mem_range.mpr (by omega),v⟩))⟩⟩
  obtain ⟨i,k⟩ := h
  refine ⟨i,k,fun l b => ?_⟩
  obtain ⟨v,w,x⟩ := e l b
  obtain ⟨m,y,z⟩ := e i k
  exact le_antisymm (le_of_not_gt fun h => z l h v w) (le_of_not_gt fun h => x i h m y)

end Track
end NR15.Flag.Aux.Weave

