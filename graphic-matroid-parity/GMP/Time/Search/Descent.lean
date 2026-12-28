import GMP.Time.Search.Coords
import GMP.Cluster.Ancestors

/-!
# Deterministic child names in the grouped cluster tree

One digit per binary branch. When a leaf is reached early its only
successor is itself on the zero digit. The other digit leads to node
zero, the empty region. Consequently different nonempty slots are
disjoint even when leaves of unequal depth are present.
-/

namespace GMP.Search.Geometry.Stride

open GMP.Cluster

def child (s : Store) (i : ℕ) (right : Bool) : ℕ :=
  if right then (node s i).right else
    if (node s i).left = 0 then i else (node s i).left

def turn (s : Store) (i e : ℕ) := (span s (node s i).right e).1

def down (s : Store) : ℕ → ℕ → ℕ → ℕ
  | 0, i, _ => i
  | d+1, i, j => down s d (child s i (decide (j%2=1))) (j/2)

def route (s : Store) (e : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, i =>
    let b := turn s i e
    b.toNat + 2 * route s e d (child s i b)

def landing (s : Store) (d i e : ℕ) := down s d i (route s e d i)

theorem turn_iff (s : Store) (i e : ℕ) :
    turn s i e = true ↔ owns s (node s i).right e := (span_spec _ _ _).1

theorem route_lt (s : Store) (e d i : ℕ) : route s e d i < 2^d := by
  induction d generalizing i with
  | zero => exact Nat.zero_lt_one
  | succ d ih =>
    have h := ih (child s i (turn s i e))
    have := Bool.toNat_le (turn s i e)
    rw [route,pow_succ]
    omega

theorem splitDigit (z : ℕ) (b : Bool) :
    decide ((b.toNat+2*z)%2=1) = b ∧ (b.toNat+2*z)/2 = z := by
  cases b <;> simp
  omega

theorem landing_step (s : Store) (d i e : ℕ) :
    landing s (d+1) i e = landing s d (child s i (turn s i e)) e := by
  rw [landing,route,down,landing]
  have pair := splitDigit (route s e d (child s i (turn s i e))) (turn s i e)
  exact congrArg₂ (down s d) (congrArg (child s i) pair.1) pair.2

variable {s : Store} {N K H i j e f d : ℕ} {b : Bool}
    (L : Layout s N K H)
include L

theorem missing (b : Bool) : child s 0 b = 0 := by
  simp [child,L.null,nullNode,Node.left,Node.right]

theorem padded (hi : Valid N i) (b : Bool) : child s i b = if b then 0 else i := by
  obtain ⟨l,r,_⟩ := L.leaf _ hi
  simp [child,l,r]

omit L in
theorem branch (q : Split s K i) (b : Bool) : branchAt s i (child s i b) := by
  have := Nat.ne_of_gt q.left.1
  cases b <;> simp [child,branchAt,this]

theorem small (hi : i ≤ K) (b : Bool) : child s i b ≤ K := by
  rcases Nat.eq_zero_or_pos i with rfl|pos
  · rw [missing L]
    exact Nat.zero_le _
  by_cases low : i ≤ N
  · rw [padded L ⟨pos,low⟩]
    split <;> omega
  have q := L.junction _ (by omega) hi
  rcases branch q b with a|a
  · exact a.trans_le q.left.2
  exact a.trans_le q.right.2

theorem inside (hi : i ≤ K) (h : owns s (child s i b) e) :
    owns s i e ∧ turn s i e = b := by
  rcases Nat.eq_zero_or_pos i with rfl|pos
  · rw [missing L] at h
    exact (owns_zero L _ h).elim
  by_cases low : i ≤ N
  · have right := (L.leaf _ ⟨pos,low⟩).2.1
    rw [padded L ⟨pos,low⟩] at h
    cases b
    · exact ⟨h,Bool.eq_false_iff.mpr (by rw [Ne,turn_iff,right]; exact owns_zero L _)⟩
    exact (owns_zero L _ h).elim
  have q := L.junction _ (by omega) hi
  have nz := Nat.ne_of_gt q.left.1
  cases b
  · simp only [child,Bool.false_eq_true,ite_false,ite_eq_right nz] at h
    refine ⟨(q.left_inside L).owns h,Bool.eq_false_iff.mpr ?_⟩
    rw [Ne,turn_iff]
    intro other
    exact (h.2.trans_eq q.join).not_ge other.1
  have y : owns s (node s i).right e := h
  exact ⟨(q.right_inside L).owns y,(turn_iff _ _ _).mpr y⟩

theorem follows (hi : i ≤ K) (h : owns s i e) :
    owns s (child s i (turn s i e)) e := by
  rcases Nat.eq_zero_or_pos i with rfl|pos
  · exact (owns_zero L _ h).elim
  by_cases low : i ≤ N
  · have right := (L.leaf _ ⟨pos,low⟩).2.1
    have no : turn s i e = false := Bool.eq_false_iff.mpr (by
      rw [Ne,turn_iff,right]
      exact owns_zero L _)
    rwa [padded L ⟨pos,low⟩,no]
  have q := L.junction _ (by omega) hi
  cases u : turn s i e
  · have no := mt (turn_iff s i e).mpr (Bool.not_eq_true _ |>.mpr u)
    rw [child,ite_eq_right (by decide),ite_eq_right (Nat.ne_of_gt q.left.1)]
    exact ((q.children L e).mp h).resolve_right no
  exact (turn_iff _ _ _).mp u

end GMP.Search.Geometry.Stride
