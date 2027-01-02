import NR15.Root.HighReach

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Tree
open NR53.Forest NR53.Phase
variable {m : ℕ} {t : TreeData}

theorem done {x : Fin m} {k : Fin (count t+1)} (q : x ∈ area m t k) :
    amount m t x k = 0 := by
  apply sum_eq_zero
  intro i _
  exact ite_eq_right (fun h => h.2 (h.1 q))

theorem Layout.doubled (h : Layout m t) (x : Fin m) (k : Fin (count t+1)) (d : ℕ) :
    let j := ladder (load m t) x d k
    ∃ l : Fin (count t+1), l.val = j.1 ∧ amount m t x k = j.2 + amount m t x l ∧
      (amount m t x l = 0 ∨ (area m t k).card + 2^d ≤ (area m t l).card) := by
  induction d generalizing k with
  | zero =>
    change ∃ l : Fin (count t+1), l.val = (tab (0,0) (count t+1) (stride (load m t) x) k).1 ∧
      amount m t x k = (tab (0,0) (count t+1) (stride (load m t) x) k).2 + amount m t x l ∧ _
    rw [tab_in _ _ k.isLt]
    obtain ⟨l,a,b,c⟩ := h.beginning x k
    exact ⟨l,a,b,c.imp done id⟩
  | succ d ih =>
    let f := ladder (load m t) x d
    change ∃ l : Fin (count t+1), l.val = (tab (0,0) (count t+1) (skip f) k).1 ∧
      amount m t x k = (tab (0,0) (count t+1) (skip f) k).2 + amount m t x l ∧ _
    obtain ⟨l,a,b,c⟩ := ih k
    obtain ⟨j,e,w,z⟩ := ih l
    unfold f
    rw [tab_in _ _ k.isLt,skip,←a,pow_succ]
    exact ⟨j,e,by omega,by omega⟩

def paths (m : ℕ) (t : TreeData) :=
  tab (fun _ => (0,0)) m (fun x => ladder (load m t) x (logFactor m + 1))

def metric (m : ℕ) (t : TreeData) (x y : ℕ) : ℤ :=
  (paths m t x (owner m t y)).2 + ((paths m t y (owner m t x)).2:ℤ)

theorem Layout.half (h : Layout m t) (x y : Fin m) :
    ((paths m t x (owner m t y)).2:ℤ) =
      ∑ i : Fin t.1, if y ∈ (readTree m t).side i ∧ x ∉ (readTree m t).side i
        then ((readTree m t).len i:ℤ) else 0 := by
  obtain ⟨k,e,a,b⟩ := owner_spec h.R h.same y
  obtain ⟨l,_,w,z⟩ := h.doubled x k (logFactor m + 1)
  have u : (area m t l).card ≤ m := by simpa using card_le_univ (area m t l)
  have q : m+2 < 2^(logFactor m+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [show amount m t x l = 0 by omega,add_zero] at w
  rw [paths,tab_in _ _ x.isLt,← e,← w,amount,←h.same,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  by_cases f : i ∈ (readTree m t).live
  · simp only [←h.R.below _ f,show h.R.area k ⊆ h.R.area (h.R.child i) ↔ y ∈ h.R.area (h.R.child i)
      from ⟨fun t => t a,b _⟩]
    split <;> simp
  simp [Nat.eq_zero_of_not_pos (mt Prices.mem_live.mpr f)]

theorem Layout.value (h : Layout m t) (x y : Fin m) :
    metric m t x y = (readTree m t).dist x y := by
  rw [metric,h.half,h.half,Prices.edge,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases u : x ∈ (readTree m t).side i <;> by_cases v : y ∈ (readTree m t).side i <;> simp [u,v]

end Tree
end NR15.Root.High
