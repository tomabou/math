import GMP.Queries.Digit.Edits
import Mathlib.Tactic.Ring

/-!
# Recourse of the digit reduction

An arbitrary interleaving of insertions and deletions admits a new
edit trace. Each original edit changes at most three adjacencies
and two group heads per level. The resulting bound depends on the
number of digits alone. In particular no factor F is paid per change.
-/

namespace GMP.Queries.Digit

variable {R : Type} {F j N d t : ℕ} {xs ys : List (Walk R)}

theorem adjacent_local (l r : List (Walk R)) (x : Walk R) :
    Local (adjacent (l++r)) (adjacent (l++x::r)) 3 := by
  rw [adjacent_append,adjacent_insert]
  have h : Local (bridge l r) (bridge l [x] ++ bridge [x] r) 3 := by
    apply Local.whole
    rw [List.length_append]
    have := bridge_size l r
    have := bridge_size l [x]
    have := bridge_size [x] r
    omega
  exact (h.pre _).post _

theorem collect_local {A : Type} (f : List (Walk R) → List A)
    (l r : List (Walk R)) (x : Walk R) {n : ℕ} (F j N : ℕ)
    (e : Local (f (bucket F j l (addr F j x) ++ bucket F j r (addr F j x)))
      (f (bucket F j l (addr F j x) ++ x :: bucket F j r (addr F j x))) n) :
    Local (collect F j N (l++r) f) (collect F j N (l++x::r) f) n := by
  apply local_flatMap _ (addr F j x)
  · intro i hi
    simp [bucket,List.filter_append,Ne.symm hi]
  · simpa [bucket,List.filter_append] using e
  · exact List.nodup_range

theorem marked_local (l r : List (Walk R)) (x : Walk R)
    (lv : All (Level F j N) (l++x::r)) :
    Local (marked F j N (l++r)) (marked F j N (l++x::r)) (2^j*2) := by
  apply collect_local
  apply Local.whole
  rw [Nat.mul_two]
  apply Nat.add_le_add
  · apply head_bound
    intro w h
    apply (lv w _).short
    rcases List.mem_append.mp h with a|b
    · exact List.mem_append_left _ (mem_bucket.mp a).1
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (mem_bucket.mp b).1)
  · apply head_bound
    intro w h
    apply (lv w _).short
    rcases List.mem_append.mp h with a|b
    · exact List.mem_append_left _ (mem_bucket.mp a).1
    · apply List.mem_append_right
      exact List.mem_cons.mpr ((List.mem_cons.mp b).imp_right (fun h => (mem_bucket.mp h).1))

theorem next_local (l r : List (Walk R)) (x : Walk R) (F j N : ℕ) :
    Local (after F j N (l++r)) (after F j N (l++x::r)) 3 :=
  collect_local adjacent _ _ _ F j N (adjacent_local _ _ _)

theorem change (pos : 0 < F) (e : Edits (Level F j N) xs ys t) :
    Edits (fun _ => True) (marked F j N xs) (marked F j N ys) (t*(2^j*2)) ∧
    Edits (Level F (j+1) N) (after F j N xs) (after F j N ys) (t*3) := by
  induction e with
  | refl =>
    simp only [Nat.zero_mul]
    exact ⟨.refl _,.refl _⟩
  | insert l r x lv =>
    have old : All (Level F j N) (l++r) := by
      intro i hi
      apply lv
      exact List.mem_append.mpr ((List.mem_append.mp hi).imp_right (List.mem_cons_of_mem _))
    simp only [Nat.one_mul]
    exact ⟨(marked_local l r x lv).path (fun _ _ => trivial) (fun _ _ => trivial),
      (next_local l r x F j N).path (level_after pos old) (level_after pos lv)⟩
  | symm _ a => exact ⟨a.1.symm,a.2.symm⟩
  | trans _ _ a b =>
    rw [Nat.add_mul,Nat.add_mul]
    exact ⟨a.1.trans b.1,a.2.trans b.2⟩
  | mono _ h a =>
    exact ⟨a.1.mono (Nat.mul_le_mul_right _ h),a.2.mono (Nat.mul_le_mul_right _ h)⟩

def drift : ℕ → ℕ
  | 0 => 0
  | d+1 => 2+6*drift d

theorem drift_bound (d : ℕ) : drift d + 1 ≤ 6^d := by
  induction d with
  | zero => simp [drift]
  | succ d ih =>
    rw [drift,pow_succ]
    omega

theorem recourse (pos : 0 < F) (e : Edits (Level F j N) xs ys t) :
    Edits (fun _ => True) (tower F N d j xs).keep (tower F N d j ys).keep
        (t*2^j*drift d) ∧
    Edits (fun _ => True) (tower F N d j xs).final (tower F N d j ys).final
        (t*3^d) := by
  induction d generalizing j xs ys t with
  | zero =>
    simp only [tower,drift,pow_zero,Nat.mul_one,Nat.mul_zero]
    exact ⟨.refl _, e.erase_guard⟩
  | succ d ih =>
    obtain ⟨a,b⟩ := change pos e
    obtain ⟨u,v⟩ := ih b
    simp only [tower]
    rw [show t*2^j*drift (d+1) = t*(2^j*2) + t*3*2^(j+1)*drift d by rw [drift]; ring,
      show t*3^(d+1) = t*3*3^d by ring]
    exact ⟨a.both u,v⟩

theorem one_change (pos : 0 < F) (d : ℕ) (ends : R → ℕ × ℕ)
    (l r : List R) (a : R)
    (bound : ∀ i ∈ l++a::r, (ends i).1 < N ∧ (ends i).2 < N) :
    Edits (fun _ => True) (reduce F N d ends (l++r)).keep
      (reduce F N d ends (l++a::r)).keep (6^d) ∧
    Edits (fun _ => True) (reduce F N d ends (l++r)).final
      (reduce F N d ends (l++a::r)).final (3^d) := by
  have e : Edits (Level F 0 N) ((l++r).map (edge ends)) ((l++a::r).map (edge ends)) 1 := by
    rw [List.map_append,List.map_append,List.map_cons]
    apply Edits.insert
    rw [← List.map_cons,← List.map_append]
    intro w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    exact Level.initial (bound i hi)
  obtain ⟨b,c⟩ := recourse (d := d) pos e
  rw [pow_zero,Nat.one_mul,Nat.one_mul] at b
  rw [Nat.one_mul] at c
  exact ⟨b.mono ((Nat.le_succ _).trans (drift_bound d)),c⟩

end GMP.Queries.Digit
