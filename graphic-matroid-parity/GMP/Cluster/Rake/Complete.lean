import GMP.Cluster.Rake.Grow
import GMP.Outer.Scales

/-!
# Logarithmic height and the final cluster hierarchy

An integer potential tracks the exponential decrease without division.
Grouping eight rounds gives at least a factor of two. All final nodes
except the last allocated one have exactly one parent.
-/

namespace GMP.Cluster.Rake

def remaining (N c : ℕ) := 2*N-c-1

def Credit (N r c : ℕ) := 9^r * remaining N c ≤ 8^r * (N-1)

def rounds (n : ℕ) := 8 * (Time.width n + 1)

structure Complete (N H : ℕ) (f : Shape) (p : Journal) : Prop where
  nonempty : 0 < N
  catalog : Catalog N (2*N-1) f p
  height : ∀ i, Valid (2*N-1) i → (p i).height ≤ H
  parent : ∀ i, 1 ≤ i → i < 2*N-1 → ∃ j, Valid (2*N-1) j ∧ (p j).owns i

variable {n N c b r : ℕ} {f : Shape} {a : Slots} {p : Journal}

theorem zero_credit (N : ℕ) : Credit N 0 N := by
  simp [Credit,remaining]
  omega

theorem Credit.next (h : Credit N r b) (dec : 9 * remaining N c ≤ 8 * remaining N b) :
    Credit N (r+1) c := by
  unfold Credit at *
  calc
    9^(r+1) * remaining N c = 9^r * (9 * remaining N c) := by rw [pow_succ,mul_assoc]
    _ ≤ 9^r * (8 * remaining N b) := Nat.mul_le_mul_left _ dec
    _ = 8 * (9^r * remaining N b) := by ac_rfl
    _ ≤ 8 * (8^r * (N-1)) := Nat.mul_le_mul_left _ h
    _ = 8^(r+1) * (N-1) := by rw [pow_succ]; ac_rfl

theorem power_gap (k : ℕ) : 8^(8*k) * 2^k ≤ (9:ℕ)^(8*k) := by
  rw [pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (by decide) k

theorem Credit.closed (h : Credit (2*n+1) (rounds n) c) : remaining (2*n+1) c = 0 := by
  by_contra nonzero
  have low : 2*n ≤ 2^Time.width n :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
  have top : (2*n+1)-1 < 2^(Time.width n+1) := by
    rw [pow_succ]
    have pos : 0 < 2^Time.width n := by positivity
    omega
  have pos : 0 < 8^rounds n := by positivity
  have upper := Nat.mul_lt_mul_of_pos_left top pos
  have bad := (power_gap (Time.width n+1)).trans
    (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero nonzero))
  exact upper.not_ge (bad.trans h)

theorem Balanced.advance (h : Balanced N c b r f a p) (done : Round b 0 a)
    (credit : Credit N r b) : Balanced N c c (r+1) f a p ∧ Credit N (r+1) c := by
  constructor
  · refine ⟨h.indexed,h.catalog,h.count,le_rfl,h.frame,h.fresh,h.roots,?_⟩
    intro i hi
    rw [heightCap,ite_eq_left hi.2]
    have old := h.height _ hi
    unfold heightCap at old
    split at old <;> omega
  apply credit.next
  have old := h.count
  have positive := h.indexed.positive
  have bound := h.bound
  unfold remaining
  by_cases many : 1 < Rake.count N a
  · have shrink := done.shrink h.indexed many
    omega
  omega

theorem Balanced.final (h : Balanced N c b r f a p) (closed : remaining N c = 0) :
    Complete N (r+1) f p := by
  have total := h.count
  have pos := h.indexed.positive
  unfold remaining at closed
  have one : Rake.count N a = 1 := by omega
  have npos : 0 < N := by omega
  have endId : 2*N-1 = c := by omega
  refine ⟨npos,by rw [endId]; exact h.catalog,?_,?_⟩
  · intro i hi
    rw [endId] at hi
    have ht := h.height _ hi
    unfold heightCap at ht
    split at ht <;> omega
  rw [endId]
  intro i lo hi
  by_contra! no
  have fresh : Fresh c p c := fun _ val own =>
    (h.catalog.before val (by omega : 0 < c) own).not_ge val.2
  obtain ⟨x,hx,last⟩ := h.roots c ⟨by omega,le_rfl⟩ fresh
  obtain ⟨y,hy,eq⟩ := h.roots i ⟨lo,hi.le⟩ no
  have same : x = y := Finset.card_le_one.mp one.le x ((h.indexed.member (x := x)).mpr hx)
    y ((h.indexed.member (x := y)).mpr hy)
  exact hi.ne (eq.symm.trans ((congrArg (fun z => (a z).id) same.symm).trans last))

theorem Balanced.complete (h : Balanced (2*n+1) c c (rounds n) f a p)
    (credit : Credit (2*n+1) (rounds n) c) : Complete (2*n+1) (rounds n) f p := by
  have done := h.final credit.closed
  refine ⟨done.nonempty,done.catalog,?_,done.parent⟩
  have total := h.count
  have pos := h.indexed.positive
  have closed := credit.closed
  unfold remaining at closed
  have endId : 2*(2*n+1)-1 = c := by omega
  intro i hi
  rw [endId] at hi
  have ht := h.height _ hi
  rwa [heightCap,ite_eq_left hi.2] at ht

end GMP.Cluster.Rake
