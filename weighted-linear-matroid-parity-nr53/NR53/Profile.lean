import NR53.PriorityTree
import NR53.Priority

/-! P.15. Retain each forward pivot row before back substitution. All initial row segments are represented in one array. -/
set_option autoImplicit false
namespace NR53.Elim.Priced
open Matrix Finset
variable {F : Type} [Field F] {n w t d k : ℕ} {A B : Table F} {X Y : Grid F}
  {v : Mem ℤ} {I : Type*} {s : ℝ}

section

structure Forward (v : Mem ℤ) (n w : ℕ) (A : Table F) (X : Grid F) : Prop where
  pivot : ∀ i < n, A.1 i < w → X i (A.1 i) = 1
  inactive : ∀ i < n, A.1 i = w → ∀ j < w, X i j = 0
  precedes : ∀ i < n, ∀ j < w, v (A.1 i) < v j → X i j = 0

variable [DecidableEq F]

def forward (v : Mem ℤ) (w t : ℕ) : ℕ → Grid F → Grid F
  | 0, X => (oneRow v w t X).2
  | d+1, X =>
    let n := 2^d
    let R := reduce n w t (lower n t X) (solve v w t d X)
    (stack n t (fun _ => 0,forward v w t d X)
      (fun _ => 0,forward v w t d R)).2

omit [DecidableEq F] in
theorem forward_stack (hw : w ≤ t) (a : Forward v n w A X) (b : Forward v n w B Y) :
    Forward v (n+n) w (unite n w t A B)
      (stack n t (fun _ => 0,X) (fun _ => 0,Y)).2 := by
  let L : Table F := (fun _ => 0,X)
  let R : Table F := (fun _ => 0,Y)
  let E : Table F := (A.1,reduce n w t A.2 B)
  change Forward _ _ _ (stack n t E B) (stack n t L R).2
  constructor
  · apply halves
    · intro i hi h
      rw [(stack_top E B hi t).1] at h ⊢
      rw [(stack_top L R hi t).2 _ (h.trans_le hw)]
      exact a.pivot i hi h
    · intro i hi h
      rw [(stack_bottom E B hi t).1] at h ⊢
      rw [(stack_bottom L R hi t).2 _ (h.trans_le hw)]
      exact b.pivot i hi h
  · apply halves
    · intro i hi h j hj
      rw [(stack_top E B hi t).1] at h
      rw [(stack_top L R hi t).2 _ (hj.trans_le hw)]
      exact a.inactive i hi h _ hj
    · intro i hi h j hj
      rw [(stack_bottom E B hi t).1] at h
      rw [(stack_bottom L R hi t).2 _ (hj.trans_le hw)]
      exact b.inactive i hi h _ hj
  · apply halves
    · intro i hi j hj h
      rw [(stack_top E B hi t).1] at h
      rw [(stack_top L R hi t).2 _ (hj.trans_le hw)]
      exact a.precedes i hi _ hj h
    · intro i hi j hj h
      rw [(stack_bottom E B hi t).1] at h
      rw [(stack_bottom L R hi t).2 _ (hj.trans_le hw)]
      exact b.precedes i hi _ hj h

theorem forward_spec (v : Mem ℤ) (d : ℕ) (hw : w ≤ t) (X : Grid F) :
    Forward v (2^d) w (solve v w t d X) (forward v w t d X) := by
  induction d generalizing X with
  | zero =>
    have h := (oneRow_spec v _ _ hw X).2
    exact ⟨fun i hi g => (h.pivot i hi g _ hi).trans (ite_eq_left rfl),
      h.inactive,oneRow_ranked _ hw X⟩
  | succ d ih =>
    rw [pow_succ,Nat.mul_two,forward,solve]
    exact forward_stack hw (ih _) (ih _)

end

/-! Elimination of a lower block preserves each of its prefixes modulo the already imposed equations of the top block. -/
section
variable {J : Type} [Fintype J] {j : J → ℕ} {c : J → F}

theorem truncated (w : ℕ) (X : Grid F) (hj : ∀ k, j k < t)
    (rel : Relation n B.2 j c) (u : k ≤ n) :
    Relation k (reduce n w t X B) j c ↔ Relation k X j c := by
  have eq (i : ℕ) (hi : i < k) :
      ∑ k, reduce n w t X B i (j k) * c k = ∑ k, X i (j k) * c k := by
    simp only [reduce,rectangle_in _ (hi.trans_le u) (hj _),sub_mul,Finset.sum_sub_distrib,dot,
      Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,rel _ (Fin.isLt _),mul_zero,Finset.sum_const_zero,sub_zero]
  exact forall_congr' fun i => forall_congr' fun hi => by rw [eq i hi]

theorem splitPrefix (a : k ≤ n+n) (X : Grid F) (c : J → F) (hj : ∀ k, j k < t) :
    Relation k X j c ↔
    Relation (min k n) X j c ∧ Relation (k-n) (lower n t X) j c := by
  constructor
  · intro h
    refine ⟨fun i hi => h i (by omega),fun i hi => ?_⟩
    have r : i < n := by omega
    simpa only [lower,rectangle_in _ r (hj _)] using h (n+i) (by omega)
  · rintro ⟨b,g⟩ i hi
    by_cases u : i < n
    · exact b i (by omega)
    · have d : i-n < n := by omega
      simpa only [lower,rectangle_in _ d (hj _),Nat.add_sub_of_le (Nat.le_of_not_lt u)]
        using g (i-n) (by omega)

theorem stacked (a : k ≤ n+n) (A B : Table F) (c : J → F) (hj : ∀ k, j k < t) :
    Relation k (stack n t A B).2 j c ↔
    Relation (min k n) A.2 j c ∧ Relation (k-n) B.2 j c := by
  rw [splitPrefix a _ c hj]
  apply and_congr
  · refine forall_congr' fun i => forall_congr' fun hi => ?_
    simp only [(stack_top A B (lt_min_iff.mp hi).2 t).2 _ (hj _)]
  · refine forall_congr' fun i => forall_congr' fun hi => ?_
    have r : i < n := by omega
    simp only [lower,rectangle_in _ r (hj _),(stack_bottom A B r t).2 _ (hj _)]

theorem initial [DecidableEq F] (v : Mem ℤ) (hw : w ≤ t) (a : k ≤ 2^d) (X : Grid F) :
    Same k t X (forward v w t d X) := by
  induction d generalizing X k with
  | zero =>
    rw [pow_zero] at a
    rcases Nat.eq_zero_or_pos k with rfl | e
    · intro J _ j hj c; simp [Relation]
    · rw [show k = 1 by omega]; exact (oneRow_spec v _ _ hw X).1
  | succ d ih =>
    rw [pow_succ,Nat.mul_two] at a
    let n := 2^d
    change k ≤ n+n at a
    intro J _ j hj c
    rw [splitPrefix a X c hj,forward,stacked a _ _ c hj]
    let R := reduce n w t (lower n t X) (solve v w t d X)
    have l := ih (min_le_right k n) X j hj c
    have r := ih (show k-n ≤ n by omega) R j hj c
    change _ ↔ Relation _ (forward _ _ _ _ _) _ _ ∧ Relation _ (forward _ _ _ _ R) _ _
    rw [← l,← r]
    by_cases g : n ≤ k
    · rw [min_eq_right g]
      have z := (solve_spec v d hw X).1 j hj c
      exact and_congr_right fun b => (truncated w _ hj (z.mp b) (by omega)).symm
    · rw [show k-n=0 by omega]
      simp [Relation]

end

end NR53.Elim.Priced
