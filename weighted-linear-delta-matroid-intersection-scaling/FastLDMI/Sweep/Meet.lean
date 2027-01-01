import FastLDMI.Sweep.Fan

/-!
# Cross-child contacts from the pre-change rows (P4)

A pair which never meets inside the schedule uses the final matrix.
The row mask is the actual branch, independent of the larger intervals
which may have been used to pay for multiplication.
-/

namespace FastLDMI.Sweep

open MM MM.Schur Matrix Finset TimeSplit
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}

def Nested (Z : Zones k n) := ∀ a b, a < b → ∀ i j,
  Z a i → Z a j → (Z b i ↔ Z b j)

def Starts (Z : Zones k n) (x y : Fin n) (t : ℕ) :=
  t ≤ k ∧ ∀ a : Fin k,
    (a.val < t → ¬ (Z a x ∧ Z a y)) ∧ (t ≤ a.val → (Z a x ↔ Z a y))

def Local (S : Scheme K k n) (Z : Zones k n) :=
  ∀ a j, ¬ Z a j → S.rho a j = 0

def outside (Y : Rect K k n) (Z : Zones k n) : Rect K k n :=
  Matrix.of fun a j => if Z a j then 0 else Y a j

def between (A : Sq K n) (S : Scheme K k n) (Y : Rect K k n) (Z : Zones k n) :=
  A + crossed S (outside Y Z) id

variable {S : Scheme K k n} {Z : Zones k n} {x y : Fin n} {t : ℕ}

theorem Nested.exists (c : Nested Z) (x y : Fin n) : ∃ t, Starts Z x y t := by
  let s := univ.filter fun a => Z a x ∧ Z a y
  by_cases h : s.Nonempty
  · let a := s.min' h
    have u := (mem_filter.mp (s.min'_mem h)).2
    refine ⟨a.val,a.isLt.le,fun b => ⟨?_,?_⟩⟩
    · intro w e
      have k : a ≤ b := s.min'_le b (mem_filter.mpr ⟨mem_univ _,e⟩)
      exact (not_lt.mpr k) w
    · intro v
      rcases (show a ≤ b from v).eq_or_lt with j|j
      · subst b; exact iff_of_true u.1 u.2
      · exact c _ _ j _ _ u.1 u.2
  · exact ⟨k,le_rfl,fun b => ⟨fun _ e => h ⟨b,mem_filter.mpr ⟨mem_univ _,e⟩⟩,
      fun u => (b.isLt.not_ge u).elim⟩⟩

theorem contact_term (a : Local S Z) (e : Starts Z x y t) (j : Fin k) (Y : Rect K k n) :
    term S (outside Y Z) j x y = if j.val < t then term S Y j x y else 0 := by
  by_cases d : j.val < t
  · have v := (e.2 j).1 d
    rw [if_pos d]
    by_cases g : Z j x
    · have h : ¬Z j y := fun w => v ⟨g,w⟩
      simp [term,outside,g,h,a j y h]
    · by_cases h : Z j y
      · simp [term,outside,g,h,a j x g]
      · simp [term,outside,g,h]
  · have v := (e.2 j).2 (Nat.le_of_not_lt d)
    rw [if_neg d]
    by_cases g : Z j x
    · simp [term,outside,g,v.mp g]
    · simp [term,a j x g,a j y (mt v.mpr g)]

theorem contact (a : Local S Z) (e : Starts Z x y t) (A : Sq K n) (Y : Rect K k n) :
    between A S Y Z x y = current A S Y t x y := by
  rw [between,Matrix.add_apply,crossed_cell,current,Matrix.of_apply]
  exact congrArg (A x y + ·) (sum_congr rfl fun j _ => contact_term a e j Y)

end
end FastLDMI.Sweep
