import FastLDMI.DTree.Records

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Heavy-light accounting for an arbitrary partition -/

def potential (n : ℕ) := 2 * (Nat.log 2 n + 1) * n

omit [DecidableEq V] in
theorem partition_sum (g : V → I) :
    ∑ i, Fintype.card (Part g i) = Fintype.card V := by
  simpa [atV] using (Bundle.sum g (fun _ => (1:ℕ))).symm

omit [DecidableEq V] in
theorem other_le {j : I} (m : Largest g j) (i : I) (n : i ≠ j) :
    Fintype.card (Part g i) * 2 ≤ Fintype.card V := by
  have h := sum_le_sum_of_subset (f:=fun i => Fintype.card (Part g i))
    (subset_univ ({i,j} : Finset I))
  rw [partition_sum,sum_pair n] at h
  have := m i
  omega

theorem small_credit {m n : ℕ} (a : m*2 ≤ n) :
    potential m + 2*m ≤ 2*(Nat.log 2 n+1)*m := by
  by_cases q : m = 0
  · simp [potential,q]
  have b : Nat.log 2 m+1 ≤ Nat.log 2 n :=
    (Nat.log_mul_base (by decide : 1 < 2) q).symm.le.trans (Nat.log_mono_right a)
  unfold potential
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

omit [DecidableEq V] in
theorem potential_split (g : V → I) (h : V) :
    (∑ i, potential (Fintype.card (Part g i))) + 2*small g ≤ potential (Fintype.card V) := by
  letI : Nonempty I := ⟨g h⟩
  obtain ⟨j,_,p⟩ := exists_max_image univ (fun i => Fintype.card (Part g i)) univ_nonempty
  have m : Largest g j := fun i => p i (mem_univ i)
  let w := fun i => Fintype.card (Part g i)
  let n := Fintype.card V
  have b (i : I) : potential (w i) + 2*w i ≤
      2*(Nat.log 2 n+1)*w i + if i = j then 2*w j else 0 := by
    by_cases q : i = j
    · subst i; rw [if_pos rfl]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log_mono_right (Fintype.card_subtype_le _))))) _
    rw [if_neg q,add_zero]; exact small_credit (other_le m i q)
  have e : ∑ i, w i = n := partition_sum _
  have q := sum_le_sum (s:=univ) (fun i _ => b i)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,e,sum_ite_eq',if_pos (mem_univ j)] at q
  have l : w j ≤ n := Fintype.card_subtype_le _
  change (∑ i, potential (w i)) + _ ≤ 2*(Nat.log 2 n+1)*n
  rw [← m.side_eq,side_sub]
  change (∑ i, potential (w i)) + 2*(n-w j) ≤ _
  omega

omit [DecidableEq V] in
theorem small_pos (s : ∃ i j, g i ≠ g j) : 0 < small g := by
  obtain ⟨i,j,n⟩ := s
  letI : Nonempty I := ⟨g i⟩
  obtain ⟨k,_,p⟩ := exists_max_image univ (fun i => Fintype.card (Part g i)) univ_nonempty
  have m : Largest g k := fun i => p i (mem_univ i)
  rw [← m.side_eq,side,Fintype.card_pos_iff]
  by_cases u : g i = k
  · exact ⟨⟨j,fun t => n (u.trans t.symm)⟩⟩
  exact ⟨⟨i,u⟩⟩

end
end FastLDMI.DTree
