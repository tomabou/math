import GMP.Near.Union.Frontier

/-!
# Bounds on unfinished descents

The rank controls the price of a successful path. The number of
vertices gives an independent bound used to cap the interpreter,
without computing any ranks.
-/

namespace GMP.Near.Union

open GMP.Cluster

variable {E : Type} {W : World E} {a : Cache} {c : Call} {p : Work} {u : ℕ}

theorem active_nil : active [] = 0 := rfl
theorem active_visit (u : ℕ) (p : Work) : active (visit u :: p) = active p := by
  simp [active,visit]

theorem active_close (u : ℕ) (p : Work) : active (close u :: p) = active p+1 := by
  simp [active,close]

theorem active_fork (g : Graph) (u : ℕ) (p : Work) : active (fork g u p) = active p+1 := by
  rw [fork,active_visit,active_visit,active_close]

theorem Deferred.active_le (d : Deferred W c a p)
    (key : ℕ → ℕ) (apart : ∀ i j, W.rank i < W.rank j → key i ≠ key j)
    (S : Finset ℕ) (covers : ∀ u, close u ∈ p → key u ∈ S) :
    active p ≤ S.card := by
  induction p using List.reverseRecOn generalizing S with
  | nil => exact Nat.zero_le _
  | append_singleton p v ih =>
    obtain ⟨b,u⟩ := v
    cases b
    · have old := ih d.before S (fun _ h => covers _ (List.mem_append_left _ h))
      simpa [active,List.countP_append] using old
    have h := d p u [] rfl
    have mem : key u ∈ S := covers u (by simp [close])
    have less (i) (hi : close i ∈ p) : key i ∈ S.erase (key u) := by
      obtain ⟨q,t,eq⟩ := List.append_of_mem hi
      have guard := d.before q i t eq
      have lt := h.smaller _ hi (Nat.ne_of_gt guard.valid.1)
      exact Finset.mem_erase.mpr ⟨apart i u lt,covers _ (List.mem_append_left _ hi)⟩
    have old := Nat.add_le_add_right (ih d.before _ less) 1
    rw [Finset.card_erase_add_one mem] at old
    simpa [active,List.countP_append] using old

theorem Deferred.valid (d : Deferred W c a p) (mem : close u ∈ p) :
    Valid (count W.g) u := by
  obtain ⟨q,t,eq⟩ := List.append_of_mem mem
  exact (d q u t eq).valid

theorem Deferred.height (d : Deferred W c a p) : active p ≤ W.h+1 := by
  rw [← Finset.card_range (W.h+1)]
  exact d.active_le W.rank (fun _ _ lt => lt.ne) _ (fun u hu =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (W.shape.height u (d.valid hu))))

theorem Deferred.count (d : Deferred W c a p) : active p ≤ Near.count W.g+1 := by
  rw [← Finset.card_range (Near.count W.g+1)]
  exact d.active_le id (fun _ _ lt eq => lt.ne (congrArg W.rank eq)) _ (fun _ hu =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (d.valid hu).2))

theorem sufficient (h : Stored W a) (hc : W.Legal c) :
    3*credit a+1+3*(count W.g+1) ≤ 10*a.size+4 := by
  have le := credit_le a
  have n : count W.g+1 ≤ a.size := by
    rw [h.size,slots]
    exact Nat.le_mul_of_pos_left _ (Nat.zero_le _ |>.trans_lt hc.1)
  omega

end GMP.Near.Union
