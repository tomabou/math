import NR53.SlotRunQueries

/-! Compute the last witness in every bucket by traversing any covering list, in any order, with repetitions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restitch.Slim
open Finset Front Phys Postorder.Split Contacts.Remap Refill Refill.Fast Packing Recovery
variable {F : Type} [Field F] [DecidableEq F] {i j k a b m n o t h r p : ℕ}
  {x : Refill.File F} {v : Ranges} {tip : Mem ℕ} {ι : Type*} {T : ι → ℝ}

def collectOne (k i : ℕ) (b : Bool) (z : Mem ℕ) :=
  if b then store z k (max (z k) (i+1)) else z

def via (key : Mem ℕ) (take : Mem Bool) (items : Mem ℕ) :=
  scan (fun _ => 0) (fun i z => collectOne (key (items i)) (items i) (take (items i)) z)

theorem via_le (key : Mem ℕ) (take : Mem Bool) (items : Mem ℕ) (m j u : ℕ) :
    via key take items m j ≤ u ↔
      ∀ i < m, take (items i) → key (items i) = j → items i < u := by
  induction m with
  | zero => simp [via,scan]
  | succ m ih =>
    have a : via key take items (m+1) j = if take (items m) = true ∧ key (items m) = j then
        max (via key take items m j) (items m+1) else via key take items m j := by
      change collectOne (key (items m)) (items m) (take (items m)) (via key take items m) j = _
      by_cases h : take (items m) = true
      · by_cases e : key (items m) = j
        · simp [collectOne,h,e]
        simp [collectOne,h,e,store_other _ _ (Ne.symm e)]
      simp [collectOne,h]
    rw [a]
    have t : (∀ i < m+1, take (items i) → key (items i) = j → items i < u) ↔
        (∀ i < m, take (items i) → key (items i) = j → items i < u) ∧
          (take (items m) → key (items m) = j → items m < u) := by
      constructor
      · exact fun h => ⟨fun i w => h i (Nat.lt_succ_of_lt w),h m (Nat.lt_succ_self _)⟩
      rintro ⟨h,g⟩ i d
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ d) with rfl|l
      · exact g
      exact h i l
    rw [t,← ih]
    split
    · rw [max_le_iff,Nat.succ_le_iff];tauto
    tauto

theorem via_id (key : Mem ℕ) (take : Mem Bool) (n : ℕ) :
    via key take id n = bucket key take n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have z : via key take id n (key n) ≤ n :=
      (via_le _ _ _ _ _ _).mpr (fun i h _ _ => h)
    change collectOne (key n) n (take n) (via key take id n) =
      if take n then store (bucket key take n) (key n) (n+1) else bucket key take n
    rw [collectOne,max_eq_right (Nat.le_succ_of_le z),ih]

theorem via_eq {key : Mem ℕ} {take : Mem Bool} {items : Mem ℕ}
    (l : ∀ i < m, items i < n)
    (q : ∀ i < n, take i → ∃ r < m, items r = i) :
    via key take items m = bucket key take n := by
  rw [← via_id]
  funext j
  apply le_antisymm
  · apply (via_le _ _ _ _ _ _).mpr
    intro i h v e
    exact (via_le key take id n j _).mp le_rfl _ (l i h) v e
  apply (via_le _ _ _ _ _ _).mpr
  intro i h v e
  obtain ⟨r,b,w⟩ := q i h v
  subst i
  exact (via_le key take items m j _).mp le_rfl _ b v e

end NR53.Branched.Restitch.Slim
