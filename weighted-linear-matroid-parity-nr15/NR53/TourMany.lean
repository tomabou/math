import NR53.Budget
import NR53.PopulationCost
import NR53.Magnitude

/-! A compact maximum tree. Leaves occupy consecutive positions from m through 2m-1, so an empty input and the unused address zero need no special sentinel. -/
set_option autoImplicit false
namespace NR53.Tournament
variable {m k i j l t : ℕ} {v h g : Mem ℕ}

section

def best (h : Mem ℕ) (k : ℕ) := max (h (2*k)) (h (2*k+1))

def node (m : ℕ) (v h : Mem ℕ) (k : ℕ) :=
  if k = 0 then 0 else if k < m then best h k else
  if k < 2*m then v (k-m) else 0

def Good (m : ℕ) (v h : Mem ℕ) := ∀ k, h k = node m v h k

def seed (m : ℕ) (v : Mem ℕ) :=
  tab 0 (2*m) (fun k => if k < m then 0 else v (k-m))

def fill (m : ℕ) (v : Mem ℕ) :=
  scan (seed m v) (fun i h =>
    let k := m-1-i
    store h k (best h k))

def tree (m : ℕ) (v : Mem ℕ) := fill m v (m-1)

theorem node_change (a : ℕ) (e : i ≠ k/2 ∨ i = 0) :
    node m v (store h k a) i = node m v h i := by
  by_cases y : i = 0
  · simp [node,y]
  have c : 2*i ≠ k := by omega
  have d : 2*i+1 ≠ k := by omega
  simp only [node,best,store_other _ _ c,store_other _ _ d]

theorem fill_ok (u : t ≤ m-1) (k : ℕ) (a : k = 0 ∨ m-1-t < k) :
    fill m v t k = node m v (fill m v t) k := by
  induction t generalizing k with
  | zero =>
    simp only [fill,scan,seed,node,tab]
    split_ifs <;> omega
  | succ t ih =>
    let r := m-1-t
    let z := fill m v t
    have d : 0 < r ∧ r < m := by unfold r;omega
    change store z r (best z r) k = node m v (store z r (best z r)) k
    have e : k ≠ r/2 ∨ k = 0 := by unfold r;omega
    rw [node_change _ e]
    by_cases f : k = r
    · rw [f,store_same,node,ite_eq_right d.1.ne',ite_eq_left d.2]
    · rw [store_other _ _ f]
      exact ih (by omega) k (by unfold r at f;omega)

theorem good (m v) : Good m v (tree m v) :=
  fun k => fill_ok le_rfl k (by omega)

namespace Good
variable (u : Good m v h)
include u

theorem leaf (e : i < m) : h (m+i) = v i := by
  rw [u _,node,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

theorem branch (a : 0 < k) (b : k < m) : h k = best h k := by
  rw [u k,node,ite_eq_right a.ne',ite_eq_left b]

theorem top_eq (z : Good m v g) (a : m ≤ k+t) : h k = g k := by
  induction t generalizing k with
  | zero => rw [u k,z k];simp [node,show ¬ k < m by omega]
  | succ t ih =>
    rcases Nat.eq_zero_or_pos k with rfl|p
    · rw [u 0,z 0];simp [node]
    by_cases b : k < m
    · rw [u.branch p b,z.branch p b,best,best,ih (k:=2*k) (by omega),ih (k:=2*k+1) (by omega)]
    · rw [u k,z k];simp [node,b]

theorem unique : h = tree m v := by
  funext k
  exact u.top_eq (good m v) (t:=m) (by omega)

end Good

end

/-! The root is bounded precisely when each of the m values is bounded. This also determines the root for m = 0. -/
section

namespace Good
variable (u : Good m v h)
include u

theorem climbs (a : 0 < k) (b : k < 2*m) : h k ≤ h 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases d : k = 1
    · rw [d]
    refine le_trans ?_ (ih (k/2) (by omega) (by omega) (by omega))
    rw [u.branch (k:=k/2) (by omega) (by omega),best]
    rcases show k = 2*(k/2) ∨ k = 2*(k/2)+1 by omega with e|e
    · exact le_max_of_le_left (le_of_eq (congrArg h e))
    · exact le_max_of_le_right (le_of_eq (congrArg h e))

theorem upper {b : ℕ} (e : ∀ i < m, v i ≤ b) (a : m ≤ k+t) : h k ≤ b := by
  have s (i) (d : m ≤ i) : h i ≤ b := by
    rw [u _,node,ite_eq_right (not_lt.mpr d)]
    split_ifs
    · exact Nat.zero_le _
    · exact e _ (by omega)
    · exact Nat.zero_le _
  induction t generalizing k with
  | zero => exact s k (by omega)
  | succ t ih =>
    rcases Nat.eq_zero_or_pos k with rfl|p
    · rw [u 0,node,ite_eq_left rfl];exact Nat.zero_le _
    by_cases d : k < m
    · rw [u.branch p d,best,max_le_iff]
      exact ⟨ih (by omega),ih (by omega)⟩
    exact s k (by omega)

theorem le_iff (b : ℕ) : h 1 ≤ b ↔ ∀ i < m, v i ≤ b := by
  refine ⟨fun d i a => ?_,fun e => u.upper e (t:=m) (by omega)⟩
  rw [← u.leaf a]
  exact (u.climbs (by omega) (by omega)).trans d

end Good

end

/-! One write changes a leaf. At each subsequent step only the parent of the current address can be incorrect, so the walk stops after a logarithmic number of steps. -/
section

abbrev State := ℕ × Mem ℕ

def up (s : State) : State :=
  let j := s.1/2
  (j,store s.2 j (if j = 0 then 0 else best s.2 j))

def climb (s : State) := scan s (fun _ => up)

def Gap (m : ℕ) (v : Mem ℕ) (s : State) :=
  s.1 < 2*m ∧ ∀ j, j ≠ s.1/2 ∨ j = 0 → s.2 j = node m v s.2 j

variable {s : State}

theorem start (a : Good m v h) (p : i < m) (c : ℕ) :
    Gap m (store v i c) (m+i,store h (m+i) c) := by
  refine ⟨show m+i < 2*m by omega,?_⟩
  intro j e
  change j ≠ (m+i)/2 ∨ j = 0 at e
  change store h (m+i) c j = node m (store v i c) (store h (m+i) c) j
  rw [node_change c e]
  by_cases u : j = m+i
  · rw [u,store_same,node,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega),Nat.add_sub_cancel_left,store_same]
  rw [store_other _ _ u,a j,node,node]
  split_ifs <;> try rfl
  rw [store_other _ _ (by omega)]

theorem Gap.step (a : Gap m v s) : Gap m v (up s) := by
  let r := s.1/2
  have z : r < m := by have := a.1;unfold r;omega
  let c := if r = 0 then 0 else best s.2 r
  refine ⟨show r < 2*m by omega,?_⟩
  intro j e
  change j ≠ r/2 ∨ j = 0 at e
  change store s.2 r c j = node m v (store s.2 r c) j
  rw [node_change c e]
  by_cases u : j = r
  · rw [u,store_same,node,ite_eq_left z]
  rw [store_other _ _ u]
  exact a.2 j (.inl u)

theorem Gap.walk (a : Gap m v s) (l : ℕ) : Gap m v (climb s l) := by
  induction l with
  | zero => exact a
  | succ l ih => exact ih.step

theorem along (s : State) (l : ℕ) : (climb s l).1 = s.1 / 2^l := by
  induction l with
  | zero => simp [climb,scan]
  | succ l ih =>
    change (climb s l).1/2 = _
    rw [ih,Nat.div_div_eq_div_mul,pow_succ]

theorem Gap.arrive (a : Gap m v s) :
    Good m v (climb s (logFactor (2*m))).2 := by
  have e : (climb s (logFactor (2*m))).1 /2 = 0 := by
    rw [along,Nat.div_div_eq_div_mul,← pow_succ]
    exact Nat.div_eq_of_lt (a.1.trans ((Nat.lt_add_of_pos_right (by decide : 0 < 2)).trans
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2*m+2))))
  intro j
  exact (a.walk _).2 j (by rw [e];omega)

def edit (m : ℕ) (h : Mem ℕ) (i c : ℕ) :=
  (climb (m+i,store h (m+i) c) (logFactor (2*m))).2

theorem change (a : Good m v h) (p : i < m) (c : ℕ) :
    edit m h i c = tree m (store v i c) :=
  (start a p c).arrive.unique

end

/-! Batch update with duplicate addresses. All assignments to the same cell write its final value. -/
section

abbrev Writes := Mem (ℕ × ℕ)

variable {e : Writes}

end

end NR53.Tournament
