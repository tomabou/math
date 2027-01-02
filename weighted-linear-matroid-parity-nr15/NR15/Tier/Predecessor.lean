import NR15.Tier.BlockCount
import NR53.QueryPath

/-! Exponential search until some earlier word passes the test.
The first word convention uses zero cost and parent zero. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Compare
open NR53 NR53.Doubling Finset

theorem dist_le (a : Grid Bool) (b i j : ℕ) : dist a b i j ≤ b*b := by
  have h (k : ℕ) (_ : k ∈ range (b*b)) : item a i j k ≤ 1 := by
    unfold item
    split <;> omega
  simpa [dist] using sum_le_sum h

def near (a : Grid Bool) (b i : ℕ) :=
  if h : 0 < i then (range i).inf' (nonempty_range_iff.mpr h.ne') (dist a b i)
  else 0

theorem near_le (a : Grid Bool) (b i : ℕ) {j : ℕ} (q : j < i) :
    near a b i ≤ dist a b i j := by
  rw [near,dite_eq_left (Nat.zero_lt_of_lt q)]
  exact inf'_le _ (mem_range.mpr q)

theorem near_attain (a : Grid Bool) (b : ℕ) {i : ℕ} (p : 0 < i) :
    ∃ j < i, dist a b i j = near a b i := by
  rw [near,dite_eq_left p]
  obtain ⟨j,r,e⟩ := exists_mem_eq_inf' (nonempty_range_iff.mpr p.ne') (dist a b i)
  exact ⟨j,mem_range.mp r,e.symm⟩

theorem near_bound (a : Grid Bool) (b i : ℕ) : near a b i ≤ b*b := by
  by_cases p : 0 < i
  · exact (near_le a b i p).trans (dist_le _ _ _ _)
  simp [near,p]

abbrev Link := ℕ × ℕ

def update (x : Link) (z j : ℕ) : Link := if z < x.1 then (z,j) else x

def minimum (f : ℕ → ℕ) (t : ℕ) :=
  NR53.scan (t+1,0) (fun j s => update s (f j) j)

theorem minimum_le (f : ℕ → ℕ) (t : ℕ) {j i : ℕ} (h : j < i) :
    (minimum f t i).1 ≤ f j := by
  induction i with
  | zero => omega
  | succ i ih =>
    change (update (minimum f t i) (f i) i).1 ≤ f j
    unfold update
    split
    · by_cases e : j = i
      · simp [e]
      · exact le_trans (by omega : f i ≤ (minimum f t i).1) (ih (by omega))
    · by_cases e : j = i
      · subst j; omega
      · exact ih (by omega)

theorem minimum_eq (f : ℕ → ℕ) (t i : ℕ) :
    let v := minimum f t i
    v.1 ≤ t → v.2 < i ∧ f v.2 = v.1 := by
  induction i with
  | zero => simp [minimum,NR53.scan]
  | succ i ih =>
    change (update (minimum f t i) (f i) i).1 ≤ t → _
    change _ → (update (minimum f t i) (f i) i).2 < i+1 ∧
      f (update (minimum f t i) (f i) i).2 = (update (minimum f t i) (f i) i).1
    unfold update
    split
    · exact fun _ => ⟨Nat.lt_succ_self _,rfl⟩
    · exact fun h => ⟨Nat.lt_succ_of_lt (ih h).1,(ih h).2⟩

def trial (a : Grid Bool) (A : Grid ℕ) (b i t : ℕ) : Link :=
  if i = 0 then (0,0) else minimum (fun j => capped a A b i j t) t i

variable {a : Grid Bool} {b n i t : ℕ} (p : i < n)

include p in
theorem trial_ge :
    let v := trial a (names a n b) b i t
    v.1 ≤ t → near a b i ≤ v.1 ∧
      (i = 0 ∨ v.2 < i ∧ dist a b i v.2 = v.1) := by
  by_cases e : i = 0
  · simp [e,trial,near]
  simp only [trial,ite_eq_right e]
  let f := fun j => capped a (names a n b) b i j t
  let v := minimum f t i
  change v.1 ≤ t → _
  intro h
  obtain ⟨q,hq⟩ := minimum_eq f t i h
  have u : dist a b i v.2 = v.1 := by
    rcases exact_cap (a := a) (b := b) p (lt_trans q p) t with e|c
    · exact e.symm.trans hq
    · exact False.elim ((not_lt.mpr h) (c.1.trans_eq hq))
  exact ⟨(near_le _ _ _ q).trans_eq u,Or.inr ⟨q,u⟩⟩

include p in
theorem trial_eq (h : near a b i ≤ t) :
    (trial a (names a n b) b i t).1 = near a b i := by
  by_cases e : i = 0
  · simp [e,trial,near]
  obtain ⟨j,q,u⟩ := near_attain a b (Nat.pos_of_ne_zero e)
  have w : capped a (names a n b) b i j t = near a b i := by
    rcases exact_cap (a := a) (b := b) p (lt_trans q p) t with v|v
    · exact v.trans u
    · exact False.elim ((not_lt.mpr h) (v.2.trans_eq u))
  have m : (trial a (names a n b) b i t).1 ≤ near a b i := by
    rw [trial,ite_eq_right e,← w]
    exact minimum_le _ _ q
  exact le_antisymm m (trial_ge p (m.trans h)).1

def pending (a : Grid Bool) (A : Grid ℕ) (b i t : ℕ) :=
  decide (t ≤ (trial a A b i t).1 + 1)

include p in
theorem pending_iff (a : Grid Bool) (b t : ℕ) :
    pending a (names a n b) b i t = true ↔ t ≤ near a b i + 1 := by
  rw [pending,decide_eq_true_eq]
  by_cases h : near a b i ≤ t
  · rw [trial_eq p h]
  constructor
  · omega
  · intro _
    by_contra m
    exact h ((trial_ge (a := a) (b := b) (t := t) p (by omega)).1.trans (by omega))

def link (a : Grid Bool) (n b i : ℕ) :=
  trial a (names a n b) b i (ceiling (near a b i + 1))

include p in
theorem link_dist (a : Grid Bool) (b : ℕ) :
    (link a n b i).1 = near a b i :=
  trial_eq p (by have := outside (near a b i + 1); omega)

include p in
theorem link_prior (a : Grid Bool) (b : ℕ) (h : 0 < i) :
    (link a n b i).2 < i ∧ dist a b i (link a n b i).2 = (link a n b i).1 := by
  have l : (link a n b i).1 ≤ ceiling (near a b i+1) := by
    rw [link_dist p]
    have := outside (near a b i+1)
    omega
  exact (trial_ge p l).2.resolve_left h.ne'

end NR15.Tier.Compare
