import NR15.Tier.Splice
import NR15.Tier.Rate

/-!
First choose a maximum-priority column for each active exterior row.
No sorting is necessary. A column presents at most one row at each
pass. The numerical owner table uses column number plus one.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Trim
open NR53
variable {F : Type} [Field F] [DecidableEq F] (X : Grid F) (a : Mem ℕ) (w : Mem ℤ)

def active (i : ℕ) := decide (a i ≠ 0) && decide (X i (a i) ≠ 0)

def update (i : ℕ) (s : Mem ℕ) :=
  if active X a i && (decide (s (a i) = 0) || decide (w (s (a i)-1) ≤ w i))
  then store s (a i) (i+1) else s

def owner (n : ℕ) := NR53.scan (fun _ => 0) (update X a w) n

def picked (n : ℕ) (i : ℕ) := decide (owner X a w n (a i) = i+1)

def pivot (n : ℕ) (i : ℕ) := owner X a w n (a i)-1

def factor (n : ℕ) (i : ℕ) :=
  X i (a i) / X (pivot X a w n i) (a i)

def reduced (n : ℕ) (i k : ℕ) :=
  if active X a i then X i k - factor X a w n i * X (pivot X a w n i) k else X i k

structure Correct (n : ℕ) (s : Mem ℕ) : Prop where
  request : ∀ i < n, active X a i = true → s (a i) ≠ 0 ∧ w i ≤ w (s (a i)-1)
  supply : ∀ k, s k ≠ 0 → s k - 1 < n ∧ a (s k-1) = k ∧ active X a (s k-1) = true

theorem active_iff (i : ℕ) :
    active X a i = true ↔ a i ≠ 0 ∧ X i (a i) ≠ 0 := by simp [active]

theorem correct (n : ℕ) : Correct X a w n (owner X a w n) := by
  induction n with
  | zero => constructor <;> simp [owner,NR53.scan]
  | succ n ih =>
    let s := owner X a w n
    change Correct X a w n s at ih
    change Correct X a w (n+1) (update X a w n s)
    unfold update
    split
    next u =>
      simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at u
      constructor
      · intro i hi e
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with p|rfl
        · obtain ⟨q,z⟩ := ih.request i p e
          by_cases g : a i = a n
          · rw [g] at q z ⊢
            simp [z.trans (u.2.resolve_left q)]
          · rw [store_other _ _ g]
            exact ⟨q,z⟩
        · simp
      · intro k g
        by_cases z : k = a n
        · simp [z,u.1]
        · rw [store_other _ _ z] at g ⊢
          obtain ⟨q,e,t⟩ := ih.supply _ g
          exact ⟨Nat.lt_succ_of_lt q,e,t⟩
    next u =>
      constructor
      · intro i hi e
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with p|rfl
        · exact ih.request _ p e
        · simp [e] at u
          exact ⟨u.1,u.2.le⟩
      · intro k g
        obtain ⟨q,e,t⟩ := ih.supply _ g
        exact ⟨Nat.lt_succ_of_lt q,e,t⟩

variable {X a w} {n i : ℕ}

theorem selected (p : picked X a w n i = true) :
    active X a i = true ∧ pivot X a w n i = i := by
  rw [picked,decide_eq_true_eq] at p
  have e := (correct X a w n).supply (a i) (by simp [p])
  simpa [pivot,p] using (show active X a (owner X a w n (a i)-1) = true ∧
    owner X a w n (a i)-1=i from ⟨e.2.2,by simp [p]⟩)

theorem assigned (w : Mem ℤ) (r : i < n) (h : active X a i = true) :
    let j := pivot X a w n i
    j < n ∧ a j = a i ∧ picked X a w n j = true ∧ w i ≤ w j := by
  obtain ⟨t,p⟩ := (correct X a w n).request i r h
  obtain ⟨u,e,_⟩ := (correct X a w n).supply (a i) t
  exact ⟨u,e,by simp only [picked,pivot,e,decide_eq_true_eq]; omega,p⟩

theorem unique (h : picked X a w n i = true) {j : ℕ}
    (g : picked X a w n j = true) (e : a i = a j) : i = j := by
  rw [← (selected h).2,← (selected g).2]
  unfold pivot
  rw [e]

end NR15.Tier.Trim
