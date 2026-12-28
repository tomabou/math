import GMP.Trail.Sweep

/-!
# Correctness of the descending-stride search

At stride `2^k` there are fewer than `2^(k+1)` accepted positions
left. The last position of the jump decides which half to skip.
A second invariant holds even for tests with no monotonicity
assumption. The result is a name on the path or the sentinel.
-/

namespace GMP.Trail

open GMP.Cost GMP.Graphic GMP.Near.Fixed

variable {C i j k a b N : ℕ} {f : ℕ → ℕ} {l u v : List ℕ}

variable {p : Bank} {d : Atlas} {z : Index}
  {q : Window} {x : Job}

abbrev Follows (z : Index) := Track (link z.2.1) z.2.1.size
abbrev reaches (z : Index) (q : Window) (i : ℕ) := (search ((z,q),i)).1.2

theorem front_mem (l : List ℕ) : front l = 0 ∨ front l ∈ l := by
  cases l with
  | nil => exact .inl rfl
  | cons x l => exact .inr List.mem_cons_self

theorem front_split (e : k < u.length) : front ((u ++ v).drop k) ∈ u := by
  rw [List.drop_append_of_le_length e.le]
  have pos : 0 < (u.drop k).length := by rw [List.length_drop]; omega
  apply List.mem_of_mem_drop (i := k)
  generalize u.drop k = w at *
  cases w
  · simp at pos
  exact List.mem_cons_self

theorem split_test (a : ∀ x ∈ u, accepts z q x = true)
    (b : ∀ x ∈ v, accepts z q x = false) :
    accepts z q (jump k (u++v)).2.1 = true ↔ 2^k ≤ u.length := by
  have p := Nat.two_pow_pos k
  change accepts z q (front ((u++v).drop (2^k-1))) = true ↔ _
  by_cases e : 2^k ≤ u.length
  · exact iff_of_true (a _ (front_split (by omega))) e
  rw [List.drop_append,List.drop_eq_nil_of_le (show u.length ≤ 2^k-1 by omega),List.nil_append]
  apply iff_of_false _ e
  rcases front_mem (v.drop (2^k-1-u.length)) with eq|m
  · rw [eq,rejects]; decide
  · rw [b _ (List.mem_of_mem_drop m)]; decide

def Partial (z : Index) (q : Window) (v : List ℕ) (k i : ℕ) :=
  ∃ u, Follows z i (u++v) ∧ u.length < 2^k ∧ ∀ x ∈ u, accepts z q x = true

theorem Partial.step (ready : Ready z.2 z.1) (hk : k ≤ z.1)
    (b : ∀ x ∈ v, accepts z q x = false) (start : Partial z q v (k+1) i) :
    Partial z q v k (pass z q k i) := by
  obtain ⟨u,t,bound,a⟩ := start
  rw [pow_succ] at bound
  simp only [pass,ready.read hk t,split_test a b]
  split
  next yes =>
    have next := t.drop (2^k)
    rw [List.drop_append_of_le_length yes] at next
    refine ⟨u.drop (2^k),?_,by rw [List.length_drop]; omega,fun x m => a _ (List.mem_of_mem_drop m)⟩
    change Follows _ (front ((u++v).drop (2^k))) _
    rwa [List.drop_append_of_le_length yes]
  next no => exact ⟨u,t,by omega,a⟩

theorem boundary (ready : Ready z.2 z.1) (t : Follows z i (u ++ v))
    (bound : (u++v).length ≤ z.2.1.size) (a : ∀ x ∈ u, accepts z q x = true)
    (b : ∀ x ∈ v, accepts z q x = false) : reaches z q i = front v := by
  have upper : u.length < 2^(z.1+1) := by
    rw [pow_succ]
    rw [List.length_append] at bound
    have := ready.limit
    have := Nat.two_pow_pos z.1
    omega
  obtain ⟨w,r,len,_⟩ := search_induct (q := q) (i := i) (z := z)
    (Partial z q v) ⟨u,t,upper,a⟩ (fun _ le _ => Partial.step ready le b)
  have empty : w = [] := List.length_eq_zero_iff.mp (by rw [pow_zero] at len; omega)
  simpa only [empty,List.nil_append] using r.start.symm

theorem within (ready : Ready z.2 z.1) (t : Follows z i l) (q : Window) :
    reaches z q i = 0 ∨ reaches z q i ∈ l := by
  let P := fun (_ j : ℕ) => ∃ u, Follows z j u ∧ ∀ x ∈ u, x ∈ l
  have step : ∀ k ≤ z.1, ∀ j, P (k+1) j → P k (pass z q k j) := by
    rintro k hk j ⟨u,e,sub⟩
    simp only [pass,ready.read hk e]
    split
    · exact ⟨_,e.drop (2^k),fun _ m => sub _ (List.mem_of_mem_drop m)⟩
    exact ⟨u,e,sub⟩
  obtain ⟨u,e,sub⟩ := search_induct (z := z) (i := i) P ⟨l,t,fun _ m => m⟩ step
  unfold reaches
  rw [← e.start]
  exact (front_mem u).imp_right (sub _)

end GMP.Trail
