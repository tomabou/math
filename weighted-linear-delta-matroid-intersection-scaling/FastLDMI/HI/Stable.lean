import FastLDMI.HI.Bins

/-!
# Linear-time stable rank passes, part 2

Traversing the old order, write the current cursor in the bucket of
each item and advance that cursor by one. The offset in a bucket is
the number of earlier items with its key.
-/
namespace FastLDMI.HI.Bins
open LDMI Finset

variable {U : Type} [DecidableEq U] {l : List U} {r : U → ℕ} {i : U}

def scatter (k : U → ℕ) : List U → (ℕ → ℕ) → (U → ℕ) → (U → ℕ)
  | [], _, out => out
  | x::xs, c, out => scatter k xs (bump c (k x)) (Function.update out x (c (k x)))

theorem fixed (k : U → ℕ) (n : i ∉ l) (c : ℕ → ℕ) (out : U → ℕ) :
    scatter k l c out i = out i := by
  induction l generalizing c out with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons,not_or] at n
    rw [scatter,ih n.2,Function.update_of_ne n.1]

theorem offset (k : U → ℕ) (sorted : l.Pairwise (fun x y => r x < r y)) (m : i ∈ l)
    (c : ℕ → ℕ) (out : U → ℕ) :
    scatter k l c out i = c (k i) +
      (l.toFinset.filter (fun y => k y = k i ∧ r y < r i)).card := by
  induction l generalizing c out with
  | nil => simp at m
  | cons a l ih =>
    obtain ⟨p,s⟩ := List.pairwise_cons.mp sorted
    have fresh : a ∉ l := fun h => lt_irrefl _ (p _ h)
    rw [scatter,List.toFinset_cons,filter_insert]
    rcases List.mem_cons.mp m with rfl|m
    · rw [fixed k fresh,Function.update_self]
      have empty : l.toFinset.filter (fun y => k y = k i ∧ r y < r i) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro j h
        obtain ⟨n,_,lt⟩ := mem_filter.mp h
        exact lt.asymm (p _ (List.mem_toFinset.mp n))
      simp [empty]
    rw [ih s m,bump]
    have lt := p _ m
    by_cases eq : k a = k i
    · rw [if_pos ⟨eq,lt⟩,eq,Function.update_self,
        card_insert_of_notMem (by simp [fresh])]
      omega
    rw [if_neg (fun h => eq h.1),Function.update_of_ne (Ne.symm eq)]

def order (axis : Axis U) (r : U → ℕ) :=
  (List.range axis.len).filterMap (Directory.reverseRanks r axis.indices)

omit [DecidableEq U] in
theorem inverse {x : U} {n : ℕ} (h : Directory.reverseRanks r l n = some x) :
    r x = n := by
  induction l with
  | nil => simp [Directory.reverseRanks] at h
  | cons a l ih =>
    change Function.update (Directory.reverseRanks r l) (r a) (some a) n = _ at h
    rcases eq_or_ne n (r a) with rfl|ne
    · rw [Function.update_self] at h
      exact congrArg r (Option.some.inj h).symm
    rw [Function.update_of_ne ne] at h
    exact ih h

omit [DecidableEq U] in
theorem sorted (axis : Axis U) (r : U → ℕ) :
    (order axis r).Pairwise fun x y => r x < r y := by
  apply List.Pairwise.filterMap _ _ List.pairwise_lt_range
  intro a b lt x hx y hy
  rwa [inverse hx,inverse hy]

def check (axis : Axis U) (r : U → ℕ) :=
  let inv := Directory.reverseRanks r axis.indices
  axis.indices.all fun x => r x < axis.len ∧ inv (r x) = some x

theorem valid {axis : Axis U} (inj : Function.Injective r) (small : ∀ x, r x < axis.len) :
    check axis r = true := by
  simp only [check,List.all_eq_true,decide_eq_true_eq]
  exact fun _ m => ⟨small _,Directory.read_rank inj m⟩

theorem complete [Fintype U] {axis : Axis U} (h : check axis r = true) :
    (order axis r).toFinset = univ := by
  simp only [check,List.all_eq_true,decide_eq_true_eq] at h
  apply eq_univ_of_forall
  intro x
  obtain ⟨n,m⟩ := h x (axis.contains _)
  exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,List.mem_range.mpr n,m⟩)

end FastLDMI.HI.Bins
