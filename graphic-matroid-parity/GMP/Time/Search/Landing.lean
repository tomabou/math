import GMP.Time.Search.Descent

/-!
# Grouped descendants form a partition

The slot of a rank can be found independently along each marked
path. A nonempty slot is an internal cluster at exactly the next
grouped depth or a single early leaf.
-/

namespace GMP.Search.Geometry.Stride

open GMP.Cluster

variable {s : Store} {N K H i j e f d : ℕ} {b : Bool} (L : Layout s N K H)
include L

theorem down_small (hi : i ≤ K) (j d : ℕ) : down s d i j ≤ K := by
  induction d generalizing i j with
  | zero => exact hi
  | succ d ih => exact ih (small L hi _ ) _

theorem landed (hi : i ≤ K) (mem : owns s i e) (d : ℕ) : owns s (landing s d i e) e := by
  induction d generalizing i with
  | zero => exact mem
  | succ d ih =>
    rw [landing_step]
    exact ih (small L hi _) (follows L hi mem)

theorem from_rank (hi : i ≤ K) (bound : j < 2^d) (h : owns s (down s d i j) e) :
    owns s i e ∧ route s e d i = j := by
  induction d generalizing i j with
  | zero => exact ⟨h,by simp at bound; exact bound.symm⟩
  | succ d ih =>
    have sub : j/2 < 2^d := by rw [pow_succ] at bound; omega
    obtain ⟨insideChild,digit⟩ := ih (small L hi _) sub h
    obtain ⟨here,step⟩ := inside L hi insideChild
    refine ⟨here,?_⟩
    simp only [route,step,digit]
    by_cases one : j%2 = 1 <;> simp [one] <;> omega

theorem route_exact (hi : i ≤ K) (bound : j < 2^d) :
    owns s (down s d i j) e ↔ owns s i e ∧ route s e d i = j := by
  refine ⟨from_rank L hi bound,?_⟩
  rintro ⟨h,rfl⟩
  exact landed L hi h _

theorem down_null (j d : ℕ) : down s d 0 j = 0 := by
  induction d generalizing j with
  | zero => rfl
  | succ d ih => rw [down,missing L,ih]

theorem down_origin (hi : i ≤ K) (v : Valid K (down s d i j)) :
    Valid K i ∧ ancestor s i (down s d i j) ∧
      (down s d i j ≤ N ∨ (node s (down s d i j)).depth = (node s i).depth + d) := by
  induction d generalizing i j with
  | zero => exact ⟨v,ancestor.refl _ _,.inr rfl⟩
  | succ d ih =>
    let b := decide (j%2=1)
    obtain ⟨ok,sub,deep⟩ := ih (small L hi b) (j := j/2) v
    rcases Nat.eq_zero_or_pos i with rfl|pos
    · have nz := ok.1
      rw [missing L] at nz
      contradiction
    refine ⟨⟨pos,hi⟩,?_,?_⟩
    · by_cases leaf : i ≤ N
      · have eq : child s i b = i := by
          have pos := ok.1
          rw [padded L (show Valid N i from ⟨by omega,leaf⟩)] at pos ⊢
          split at pos <;> simp_all
        rw [eq] at sub
        rw [down]
        change ancestor s i (down s d (child s i b) (j/2))
        rwa [eq]
      have q := L.junction _ (by omega) hi
      have a : ancestor s i (child s i b) := by
        rcases branch q b with h|h
        · rw [h]; exact q.left_inside L
        rw [h]; exact q.right_inside L
      exact a.trans sub
    rcases deep with low|deep
    · exact .inl low
    by_cases leaf : i ≤ N
    · have eq : child s i b = i := by
        have active := ok.1
        rw [padded L (show Valid N i from ⟨pos,leaf⟩)] at active ⊢
        split at active <;> simp_all
      have short : ∀ (v j : ℕ), down s v i j ≤ N := by
        intro v
        induction v with
        | zero => exact fun _ => leaf
        | succ v step =>
          intro j
          rw [down,padded L ⟨pos,leaf⟩]
          split
          · rw [down_null L]; exact Nat.zero_le _
          exact step _
      exact .inl (short _ _)
    have q := L.junction _ (by omega) hi
    have deeper := (L.below _ ⟨pos,hi⟩ _ ok (branch q b)).2
    right
    exact deep.trans (by rw [deeper]; omega)

end GMP.Search.Geometry.Stride
