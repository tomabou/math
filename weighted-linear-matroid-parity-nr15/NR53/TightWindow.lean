import NR53.Batch

/-! A tight endpoint can change the choice of representatives of earlier flips.
Repartitioning it from the initial basis produces an actual chain, with no
requirement that the intermediate representatives of the sweep are nested. -/
set_option autoImplicit false
namespace NR53.Ordinary
open Finset
open scoped symmDiff
variable {F : Type} [Field F] {r p d v : ℕ} {A : Mat F r p}
  {J K H : Selection p} {S T U : Selection r}

theorem Path.concat {q w : List (Selection p)} (g : NR53.Path A J S H U q)
    (h : NR53.Path A H U K T w) : NR53.Path A J S K T (w ++ q) := by
  induction h with
  | start => exact g
  | step _ h ih => exact .step ih h

theorem equal_of_zero (x : Completed A J S) (y : Completed A K T)
    (sub : T ⊆ S) (dist : distance J K = 0) : J = K ∧ S = T := by
  have e : J = K := by
    unfold distance at dist
    exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))
      (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))
  subst K
  have := x.2
  have := y.2
  exact ⟨rfl,(eq_of_subset_of_card_le sub (by omega)).symm⟩

theorem repartition (x : Completed A J S) (y : Completed A K T) (sub : T ⊆ S)
    (lo : Lower A J S d) (count : K.card = J.card+v) (dist : distance J K = v*d) :
    ∃ q, NR53.Path A J S K T q ∧ (∀ z ∈ q, z.card = d) ∧ q.length = v := by
  classical
  induction v generalizing J S with
  | zero =>
    rw [Nat.zero_mul] at dist
    obtain ⟨rfl,rfl⟩ := equal_of_zero x y sub dist
    exact ⟨[],.start x,by simp,rfl⟩
  | succ v ih =>
    obtain ⟨P⟩ := partition_exists x y
    have fin : ∃ k ∈ P.forward, distance J (P.next k) ≤ d := by
      by_contra! bad
      have fc : v+1 ≤ P.forward.card := by have := P.forward_count x y; omega
      have big : (v+1)*(d+2) ≤ 2*(K \ J).card := by
        calc
          _ ≤ P.forward.card*(d+2) := Nat.mul_le_mul_right _ fc
          _ = ∑ _ ∈ P.forward, (d+2) := by rw [sum_const,smul_eq_mul]
          _ ≤ _ := (sum_le_sum (g := fun k => distance J (P.next k)+1)
            (fun k hk => Nat.succ_le_succ (bad k hk))).trans (P.row_budget x)
      rw [Nat.mul_add] at big
      have := card_sdiff_add_card_inter J K
      have e := card_sdiff_add_card_inter K J
      rw [inter_comm K J] at e
      unfold distance at dist
      omega
    obtain ⟨k,hk,le⟩ := fin
    have aug := P.augment hk
    have len := le.antisymm (lo _ _ aug)
    have cut : T ⊆ P.rest k := by
      intro i hi
      by_cases e : P.unit i = k
      · exact mem_swapPart.mpr (Or.inr ⟨hi,e⟩)
      · exact mem_swapPart.mpr (Or.inl ⟨sub hi,e⟩)
    have rem : distance (P.next k) K = v*d := by
      have no : (J ∆ P.next k) ∩ (P.next k ∆ K) = ∅ := by
        ext i
        by_cases e : P.pair i = k <;>
          simp [Finset.mem_symmDiff,Partition.next,e]
      have hd := triangle_exact J (P.next k) K
      rw [no,card_empty] at hd
      rw [Nat.succ_mul] at dist
      omega
    obtain ⟨q,path,all,num⟩ := ih aug.1 cut (Path.monotone_after_shortest x lo aug len)
      (by have := aug.gain x; omega) rem
    refine ⟨_, Path.concat (.step (.start x) aug) path, ?_, by simp [num]⟩
    intro z hz
    rcases List.mem_append.mp hz with h|h
    · exact all z h
    · rw [List.mem_singleton.mp h,card_diff,len]

theorem Window.of_endpoint (x : Completed A J S) (y : Completed A K T)
    (sub : T ⊆ S) (lo : Lower A J S d) (pos : 0 < d) (many : 0 < v)
    (count : K.card = J.card+v) (dist : distance J K = v*d) :
    Window A J S K T d v := ⟨pos,many,lo,repartition x y sub lo count dist⟩

end NR53.Ordinary
