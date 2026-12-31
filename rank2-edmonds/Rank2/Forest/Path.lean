import Rank2.Forest.Sparse

/-! Powers of the parent map and logarithmic search on a path.
No monotonicity of the tested row equalities is required. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Tree
open Rank2.Internal

variable {m : ℕ} {K : Type} [Field K] {B : Support m} {i : Fin m}
    {a : Left m K} {C : Mid m K} {b : Right m K}
    (T : Tree B)

theorem reaches (i : Fin m) (hi : B i = true) :
    ∀ t : ℕ, t ≤ T.depth i → ∃ j, B j = true ∧ T.depth j = t := by
  refine T.descend (P := fun u =>
    ∀ t : ℕ, t ≤ T.depth u → ∃ j, B j = true ∧ T.depth j = t) ?_ ?_ i hi
  · intro t ht
    exact ⟨_,T.mem,by rw [T.base] at ht ⊢; omega⟩
  · intro j hj hn ih t ht
    by_cases he : T.depth j = t
    · exact ⟨j,hj,he⟩
    · exact ih t (by have := T.up j hj hn; omega)

theorem depth_lt (hi : B i = true) : T.depth i < count B := by
  let v := Finset.univ.filter fun j => B j
  have h : Finset.range (T.depth i+1) ⊆ v.image T.depth := by
    intro t ht
    obtain ⟨j,hj,he⟩ := T.reaches i hi t (Nat.le_of_lt_succ (Finset.mem_range.mp ht))
    exact Finset.mem_image.mpr ⟨j,by simp [v,hj],he⟩
  change T.depth i + 1 ≤ v.card
  simpa only [Finset.card_range] using
    (Finset.card_le_card h).trans (Finset.card_image_le (s := v) (f := T.depth))

theorem depth_lt_size (hi : B i = true) : T.depth i < m := by
  apply (T.depth_lt hi).trans_le
  unfold count
  exact (Finset.card_filter_le _ _).trans (by simp)

def jump : ℕ → Fin m → Fin m
  | 0,i => T.parent i
  | n+1,i => jump n (jump n i)

@[simp] theorem jump_root (n : ℕ) : T.jump n T.root = T.root := by
  induction n with
  | zero => exact T.rooted
  | succ n ih => rw [jump,ih,ih]

theorem jump_stays (n : ℕ) (hi : B i = true) : B (T.jump n i) = true := by
  induction n generalizing i with
  | zero => exact T.stays i hi
  | succ n ih => exact ih (ih hi)

theorem jump_depth (n : ℕ) (hi : B i = true) :
    T.depth (T.jump n i) = T.depth i - 2^n := by
  induction n generalizing i with
  | zero =>
    rw [jump,pow_zero]
    by_cases he : i = T.root
    · rw [he,T.rooted,T.base]
      rfl
    · rw [T.up i hi he,Nat.add_sub_cancel]
  | succ n ih =>
    rw [jump,ih (T.jump_stays n hi),ih hi,pow_succ,Nat.mul_two,Nat.sub_sub]

theorem jump_top {n : ℕ} (hi : B i = true) (hn : T.depth i ≤ 2^n) :
    T.jump n i = T.root := by
  by_contra h
  have := T.up _ (T.jump_stays n hi) h
  rw [T.jump_depth _ hi] at this
  omega

def locate (P : Fin m → Prop) [DecidablePred P] : ℕ → Fin m → Fin m
  | 0,i => i
  | n+1,i => if P (T.jump n i) then locate P n i else locate P n (T.jump n i)

theorem locate_spec (P : Fin m → Prop) [DecidablePred P] (n : ℕ)
    (hi : B i = true) (hlo : ¬P i) (hhi : P (T.jump n i)) :
    let j := T.locate P n i
    B j = true ∧ j ≠ T.root ∧ ¬P j ∧ P (T.parent j) := by
  induction n generalizing i with
  | zero =>
    rw [locate]
    refine ⟨hi,?_,hlo,hhi⟩
    intro he
    rw [jump,he,T.rooted,← he] at hhi
    exact hlo hhi
  | succ n ih =>
    rw [locate,jump] at *
    split
    · exact ih hi hlo (by assumption)
    · exact ih (T.jump_stays n hi) (by assumption) hhi

variable {T}

theorem Oriented.locate_failure (h : T.Oriented C b) (hl : Live B b)
    {x : K} {P : Fin m → Prop} [DecidablePred P] {n : ℕ}
    (hp : ∀ j, B j = true → (P j ↔ row a j = x • row (T.predicted C b) j))
    (hr : P T.root) (hi : B i = true) (hne : ¬P i) (hn : m ≤ 2^n) :
    let j := T.locate P n i
    B j = true ∧ j ≠ T.root ∧
      (direct a b j ≠ 0 ∨ mixed a C b (T.parent j) j ≠ 0) := by
  have hhi : P (T.jump n i) := by
    rw [T.jump_top hi ((T.depth_lt_size hi).le.trans hn)]
    exact hr
  obtain ⟨hj,hjr,hlo,hh⟩ := T.locate_spec P n hi hne hhi
  refine ⟨hj,hjr,?_⟩
  by_contra! he
  exact hlo ((hp _ hj).mpr (h.step hl hj hjr ((hp _ (T.stays _ hj)).mp hh) he.1 he.2))

end Rank2.Forest.Tree
