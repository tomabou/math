import FastLDMI.Window.Return

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D : Data V K} {s : State V K} {M : Model D}
  {i j k : V} {a b : Option V} {m n : ℕ} {f : V → K} {c : K}
  {d : V → ℕ} {P : Finset V} {r : ℕ → ℕ} {q : Option V → ℕ}

/-!
# Integer labels for a normalized scan order

Insertion occurs just after the parent. At most one inserted position
per physical coordinate is used. Sorting by these labels each tick
avoids traversing gaps in the label range.
-/

def dilate (m : ℕ) (i : ℕ) := i + (i-1)*m

def schedule [DecidableEq K] (s : State V K) (d : V → ℕ) (m : ℕ) :
    Option V → ℕ := by
  classical
  exact fun a => match a with
    | none => 1
    | some i => if extra s (some i) then dilate m (s.born i) + d i + 1 else dilate m (s.stamp i)

theorem dilate_mono (m : ℕ) : StrictMono (dilate m) := by
  intro a b l
  exact Nat.add_lt_add_of_lt_of_le l (Nat.mul_le_mul_right m (Nat.sub_le_sub_right l.le _))

theorem dilate_gap {i j : ℕ} (p : 0 < i) (h : i < j) (k : ℕ) (l : k < m) :
    dilate m i + k + 1 < dilate m j := by
  refine lt_of_lt_of_le ?_ ((dilate_mono m).monotone h)
  rw [dilate,dilate,Nat.succ_sub_one]
  have t : i*m = (i-1)*m+m := by rw [← Nat.succ_mul, show (i-1).succ = i by omega]
  omega

variable [DecidableEq K] (h : s.Closed M) (b₀ : ∀ i, d i < m)
include h b₀

theorem schedule_ok : Reorder s (dilate m) (schedule s d m) := by
  classical
  have x (i : V) (e : extra s (some i)) :
      schedule s d m (some i) = dilate m (s.born i) + d i + 1 := by simp [schedule,e]
  have t (i j : V) (l : 0 < s.stamp i) (g : extra s (some j)) (k : s.tag j = s.tag i) :
      schedule s d m (some j) < dilate m (s.stamp i) := by
    rw [x j g,(State.has_tag k).2.2]
    exact dilate_gap (h.valid.prev (h.valid.eligible l).active) (h.valid.before l) _ (b₀ _)
  refine ⟨dilate_mono _,by simp [dilate],?_,?_,?_,t⟩
  · rintro (_|j)
    · exact iff_of_true (State.known_none _) Nat.zero_lt_one
    by_cases e : extra s (some j)
    · rw [x _ e]
      exact iff_of_true (inserted h e).2.1 (Nat.succ_pos _)
    simp only [schedule,e,if_false,State.known_some]
    rw [← (dilate_mono m).lt_iff_lt (a := 0) (b := s.stamp j)]
    simp [dilate]
  · rintro (_|i) e
    · simp [schedule,dilate,State.rank]
    simp [schedule,e,State.rank]
  · rintro (_|i) e
    · cases e
    exact t i i (inserted h e).2.1 e rfl

end
end FastLDMI.Gliding
