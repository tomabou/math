import FastLDMI.Scan.Valid

/-!
# Extending the first-contact ledger
-/
open Matrix
open scoped Matrix
namespace FastLDMI.Scan.State

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {D : Data V K} {s : State V K} {i j : V} {a b : Option V}

theorem stamp_new : (s.commit D i).stamp i = s.last+1 := by simp [commit]
theorem vector_new : (s.commit D i).vector i = s.trial D i := by
  simp [vector,trial,commit]

theorem stamp_old (e : j ≠ i) : (s.commit D i).stamp j = s.stamp j := by simp [commit,e]
theorem vector_old (e : j ≠ i) : (s.commit D i).vector j = s.vector j := by
  simp [commit,vector,e]

theorem seen_old (h : s.seen j = true) : (s.commit D i).seen j = true := by simp [commit,h]
theorem first_old (h : s.seen j = true) : (s.commit D i).first j = s.first j := by
  simp [commit,h]

theorem rank_new : (s.commit D i).rank (some i) = s.last+1 := stamp_new

omit [Fintype V] [DecidableEq V] [DecidableEq K] [Field K] in

theorem fresh (z : s.stamp i = 0) (g : s.known a) : a ≠ some i := by
  rintro rfl
  change 0 < s.stamp i at g; omega

theorem rank_old (z : s.stamp i = 0) (g : s.known a) :
    (s.commit D i).rank a = s.rank a := by
  cases a
  · rfl
  · exact stamp_old (fun t => fresh z g (congrArg some t))

theorem row_old (z : s.stamp i = 0) (g : s.known a) :
    (s.commit D i).row D a = s.row D a := by
  cases a with
  | none => rfl
  | some j =>
    rw [row,row,vector_old (fun t : j = i => fresh z g (congrArg some t))]

theorem past (z : s.stamp i = 0) (g : s.known a) : (s.commit D i).known a := by
  rw [known,rank_old z g]
  exact g

theorem split_known (g : (s.commit D i).known a) : s.known a ∨ a = some i := by
  rcases a with _|j
  · exact .inl (known_none _)
  · by_cases e : j = i
    · exact Or.inr (congrArg some e)
    · rw [known_some,stamp_old e] at g; exact .inl g

namespace Book
variable (h : s.Book D) (z : s.stamp i = 0)
include h z

theorem limit {a : Option V} (q : s.known a) :
    (s.commit D i).rank a < s.last+1 := by
  rw [rank_old z q]; exact Nat.lt_succ_of_le (h.bound a)

theorem commit_bound (a : Option V) : (s.commit D i).rank a ≤ (s.commit D i).last := by
  by_cases q : (s.commit D i).known a
  · rcases split_known q with e|rfl
    · exact (h.limit z e).le
    · rw [rank_new]; exact le_rfl
  · exact le_trans (le_of_not_gt q) (Nat.zero_le _)

theorem commit_unique (x : (s.commit D i).known a) (y : (s.commit D i).known b)
    (eq : (s.commit D i).rank a = (s.commit D i).rank b) : a = b := by
  rcases split_known x with g|rfl <;> rcases split_known y with f|rfl
  · rw [rank_old z g,rank_old z f] at eq; exact h.unique g f eq
  · rw [rank_new] at eq; exact ((h.limit z g).ne eq).elim
  · rw [rank_new] at eq; exact ((h.limit z f).ne eq.symm).elim
  · rfl

theorem commit_record (q : (s.commit D i).known a)
    (g : (s.commit D i).row D a j ≠ 0) : (s.commit D i).seen j = true := by
  rcases split_known q with x|rfl
  · rw [row_old z x] at g; exact seen_old (h.recorded x g)
  · rw [row,vector_new] at g
    simp [commit,g]

theorem commit_first (e : (s.commit D i).seen j = true) :
    (s.commit D i).known ((s.commit D i).first j) ∧
    (s.commit D i).row D ((s.commit D i).first j) j ≠ 0 := by
  by_cases t : s.seen j = true
  · rw [first_old t,row_old z (h.exists_at t)]
    exact ⟨past z (h.exists_at t),h.contact t⟩
  · have n : (D.B *ᵥ s.trial D i) j ≠ 0 := by simpa [commit,t] using e
    have y : (s.commit D i).first j = some i := by simp [commit,t,n]
    rw [y,known_some,stamp_new,row,vector_new]
    exact ⟨Nat.succ_pos _,n⟩

theorem commit_early (q : (s.commit D i).known a)
    (g : (s.commit D i).row D a j ≠ 0) :
    (s.commit D i).rank ((s.commit D i).first j) ≤ (s.commit D i).rank a := by
  rcases split_known q with x|rfl
  · rw [row_old z x] at g
    have p := h.recorded x g
    rw [first_old p,rank_old z (h.exists_at p),rank_old z x]
    exact h.early x g
  · rw [rank_new]
    exact h.commit_bound z _

theorem commit : (s.commit D i).Book D :=
  ⟨h.commit_bound z,h.commit_unique z,h.commit_record z,
   fun e => (h.commit_first z e).1,fun e => (h.commit_first z e).2,h.commit_early z⟩

end Book
end FastLDMI.Scan.State
