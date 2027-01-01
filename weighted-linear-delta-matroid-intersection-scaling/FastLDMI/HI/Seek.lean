import FastLDMI.HI.Directory

/-!
# Short-circuiting loops

A row or column scan returns the first nonempty response. The
interval version uses a half-open interval of nonnegative indices.
-/
namespace FastLDMI.HI
open LDMI

variable {U A : Type} {f : U → Option A} {l : List U} {a : A}

def seek (f : U → Option A) : List U → Option A
  | [] => none
  | x :: t => match f x with
    | some y => some y
    | none => seek f t

theorem seek_none (h : seek f l = none) (x : U) (m : x ∈ l) : f x = none := by
  induction l with
  | nil => simp at m
  | cons y t ih =>
    rw [seek] at h
    cases e : f y with
    | some a => simp [e] at h
    | none =>
      rcases List.mem_cons.mp m with rfl|mem
      · exact e
      exact ih (by simpa [e] using h) mem

theorem seek_some [DecidableEq U] (h : seek f l = some a) :
    ∃ x ∈ l, f x = some a ∧ ∀ y ∈ l, l.idxOf y < l.idxOf x → f y = none := by
  induction l with
  | nil => simp [seek] at h
  | cons y t ih =>
    rw [seek] at h
    cases e : f y with
    | some b =>
      simp [e] at h
      exact ⟨y,List.mem_cons_self,by rw [e,h],by simp⟩
    | none =>
      obtain ⟨x,m,hit,prior⟩ := ih (by simpa [e] using h)
      have ne : y ≠ x := by rintro rfl; simp [hit] at e
      refine ⟨x,List.mem_cons_of_mem _ m,hit,?_⟩
      intro z hz lt
      rcases List.mem_cons.mp hz with rfl|n
      · exact e
      by_cases eq : z = y
      · exact eq.symm ▸ e
      exact prior _ n (by simpa [List.idxOf_cons,ne,Ne.symm eq] using lt)

def interval (lo hi : ℕ) := List.range' lo (hi - lo)

@[simp] theorem interval_mem {i lo hi : ℕ} :
    i ∈ interval lo hi ↔ lo ≤ i ∧ i < hi := by
  rw [interval,List.mem_range']
  constructor
  · rintro ⟨t,a,b⟩; omega
  intro h
  refine ⟨i-lo,?_,?_⟩ <;> omega

@[simp] theorem interval_length (lo hi : ℕ) : (interval lo hi).length = hi-lo :=
  List.length_range'

theorem ordered_range (i lo m : ℕ) (n : i ∈ List.range' lo m) :
    (List.range' lo m).idxOf i = i-lo := by
  induction m generalizing lo with
  | zero => simp at n
  | succ m ih =>
    rw [List.range'_succ] at n ⊢
    rcases List.mem_cons.mp n with rfl|k
    · simp
    have lt := List.left_le_of_mem_range' k
    have ne : lo ≠ i := by omega
    simp [ne,ih _ k]
    omega

theorem interval_pick {lo hi : ℕ} {p : ℕ → Option A}
    (h : seek p (interval lo hi) = some a) :
    ∃ i, lo ≤ i ∧ i < hi ∧ p i = some a ∧ ∀ j, lo ≤ j → j < i → p j = none := by
  obtain ⟨i,m,hit,w⟩ := seek_some h
  obtain ⟨l,u⟩ := interval_mem.mp m
  refine ⟨i,l,u,hit,?_⟩
  intro j a b
  have k := interval_mem.mpr ⟨a,b.trans u⟩
  apply w _ k
  unfold interval
  rw [ordered_range _ _ _ k,ordered_range _ _ _ m]
  omega

end FastLDMI.HI
