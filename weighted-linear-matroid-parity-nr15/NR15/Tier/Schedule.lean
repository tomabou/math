import NR15.Tier.Predecessor

/-!
Scheduling a nearest-predecessor tree without a traversal. Insert each
new word just after its parent, shifting all following times by twice
the edge cost plus two. Each word is requested only once.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Compare
open Finset NR53

theorem dist_self (a : Grid Bool) (b i : ℕ) : dist a b i i = 0 := by simp [dist,item]

theorem dist_symm (a : Grid Bool) (b i j : ℕ) : dist a b i j = dist a b j i := by
  unfold dist
  apply sum_congr rfl
  intro k _
  simp [item,eq_comm]

theorem dist_tri (a : Grid Bool) (b i j k : ℕ) :
    dist a b i k ≤ dist a b i j + dist a b j k := by
  unfold dist
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro z _
  unfold item
  split_ifs <;> first | omega | grind

def shifted (m : Mem ℕ) (r d : ℕ) (k : ℕ) :=
  if m k ≤ r then m k else m k + 2*(d+1)

def insertAt (m : Mem ℕ) (i : ℕ) (v : Link) :=
  let r := if i = 0 then 0 else m v.2
  tab 0 (i+1) (fun j => if j = i then r+(v.1+1) else shifted m r v.1 j)

def times (w : Mem Link) :=
  NR53.scan (fun _ => 0) (fun i m => insertAt m i (w i))

def length (a : Grid Bool) (b n : ℕ) := ∑ i ∈ range n, 2*(near a b i+1)

structure Ordered (a : Grid Bool) (b n : ℕ) (m : Mem ℕ) : Prop where
  bound : ∀ i < n, m i ≤ length a b n
  inj : ∀ i < n, ∀ j < n, m i = m j → i = j
  lipschitz : ∀ i < n, ∀ j < n, m i ≤ m j → dist a b i j + m i ≤ m j

variable {a : Grid Bool} {b n : ℕ} {m : Mem ℕ}

theorem shifted_le (m : Mem ℕ) (r d i j : ℕ) (h : shifted m r d i ≤ shifted m r d j) :
    m i ≤ m j ∧ shifted m r d i + m j ≤ shifted m r d j + m i := by
  unfold shifted at *
  split_ifs at * <;> omega

theorem inserted (m : Mem ℕ) (n : ℕ) (v : Link) :
    insertAt m n v n = (if n = 0 then 0 else m v.2) + (v.1 + 1) := by
  simp [insertAt]

theorem old (m : Mem ℕ) {i n : ℕ} (h : i < n) (v : Link) :
    insertAt m n v i = shifted m (m v.2) v.1 i := by
  have p := Nat.zero_lt_of_lt h
  simp [insertAt,h.ne,p.ne',tab_in _ _ (Nat.lt_succ_of_lt h)]

theorem Ordered.extend (h : Ordered a b n m) (v : Link) (e : v.1 = near a b n)
    (prior : 0 < n → v.2 < n ∧ dist a b n v.2 = v.1) :
    Ordered a b (n+1) (insertAt m n v) := by
  have cross {i} (hi : i < n) : insertAt m n v i ≠ insertAt m n v n := by
    rw [old _ hi,inserted,ite_eq_right (Nat.zero_lt_of_lt hi).ne']
    unfold shifted
    split <;> omega
  constructor
  · intro i hi
    rw [length,sum_range_succ,← e]
    by_cases z : i = n
    · subst i
      rw [inserted]
      split
      · omega
      next u =>
        have x := h.bound _ (prior (Nat.pos_of_ne_zero u)).1
        unfold length at x
        omega
    have l : i < n := by omega
    rw [old _ l]
    have x := h.bound _ l
    unfold length at x
    unfold shifted
    split <;> omega
  · intro i hi j hj eq
    rcases (Nat.lt_succ_iff_lt_or_eq.mp hi) with s|rfl <;>
      rcases (Nat.lt_succ_iff_lt_or_eq.mp hj) with t|rfl
    · rw [old _ s,old _ t] at eq
      exact h.inj i s j t (le_antisymm (shifted_le _ _ _ _ _ eq.le).1
        (shifted_le _ _ _ _ _ eq.ge).1)
    · exact False.elim (cross s eq)
    · exact False.elim (cross t eq.symm)
    · rfl
  · intro i hi j hj le
    rcases (Nat.lt_succ_iff_lt_or_eq.mp hi) with s|rfl <;>
      rcases (Nat.lt_succ_iff_lt_or_eq.mp hj) with t|rfl
    · rw [old _ s,old _ t] at le ⊢
      obtain ⟨w,y⟩ := shifted_le _ _ _ _ _ le
      have := h.lipschitz _ s _ t w
      omega
    · have p := Nat.zero_lt_of_lt s
      obtain ⟨u,r⟩ := prior p
      rw [old _ s,inserted,ite_eq_right p.ne'] at le ⊢
      unfold shifted at le ⊢
      split at le
      next w =>
        simp only [ite_eq_left w]
        have := h.lipschitz _ s _ u w
        have g := dist_tri a b i v.2 j
        rw [dist_symm _ _ v.2 j] at g
        omega
      · omega
    · have p := Nat.zero_lt_of_lt t
      obtain ⟨u,r⟩ := prior p
      rw [old _ t,inserted,ite_eq_right p.ne'] at le ⊢
      unfold shifted at le ⊢
      split at le
      · omega
      next w =>
        simp only [ite_eq_right w]
        have := h.lipschitz _ u _ t (not_le.mp w).le
        have := dist_tri a b i v.2 j
        omega
    · simp [dist_self]

theorem ordered (a : Grid Bool) (n b : ℕ) :
    Ordered a b n (times (tab (0,0) n (link a n b)) n) := by
  suffices g : ∀ k, k ≤ n → Ordered a b k (times (tab (0,0) n (link a n b)) k) from
    g n le_rfl
  intro k
  induction k with
  | zero => intro; constructor <;> intro i h <;> omega
  | succ k ih =>
    intro h
    have p : k < n := h
    rw [times,NR53.scan,tab_in _ _ p]
    exact (ih p.le).extend _ (link_dist p _ _) (link_prior p _ _)

end NR15.Tier.Compare
