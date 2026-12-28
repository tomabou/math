import GMP.Tour.History.Memory
import GMP.Tour.Transition

/-!
# Direct addresses of completed dyadic intervals

A row of bits+1 cells is appended at each new date. At date s the
cell in column i is used exactly when 2^i divides s. The interval
represented by that cell is [s-2^i,s]. Empty cells have no meaning.
-/

namespace GMP.Tour.History

abbrev Times := ℕ → ℕ → ℕ

def slot (bits s i : ℕ) := (s-1)*(bits+1)+i

def Interval (L Q : ℕ) (r : Times) (s i : ℕ) (a : Atlas) :=
  Maps L (r (s-2^i)) (r s) a ∧ a.1.size ≤ 2^i*Q

structure Valid (L Q bits : ℕ) (r : Times) (t : ℕ) (a : Store) : Prop where
  size : a.size = t*(bits+1)
  done : ∀ s, 0 < s → s ≤ t → ∀ i ≤ bits, 2^i ∣ s →
    Interval L Q r s i (entry a (slot bits s i))

structure Partial (L Q bits : ℕ) (r : Times) (t j : ℕ) (a : Store) : Prop where
  size : a.size = t*(bits+1)+(j+1)
  done : ∀ s, 0 < s → s ≤ t → ∀ i ≤ bits, 2^i ∣ s →
    Interval L Q r s i (entry a (slot bits s i))
  row : ∀ i ≤ j, 2^i ∣ t+1 → Interval L Q r (t+1) i (entry a (slot bits (t+1) i))

variable {L Q bits t i j s : ℕ} {r r' : Times} {a : Store}

theorem slot_lt (pos : 0 < s) (endBy : s ≤ t) (hi : i ≤ bits) :
    slot bits s i < t*(bits+1) := by
  have lt : s-1+1 ≤ t := by omega
  have lim := Nat.mul_le_mul_right (bits+1) lt
  rw [Nat.succ_mul] at lim
  unfold slot
  omega

theorem entry_old (a : Store) (x : Atlas) (hi : i < a.size) :
    entry (a.push x) i = entry a i := by simp [entry,Array.getElem?_push,hi,hi.ne]

theorem entry_new (a : Store) (x : Atlas) : entry (a.push x) a.size = x := by simp [entry]

theorem Valid.empty (L Q bits : ℕ) (r : Times) : Valid L Q bits r 0 #[] := by
  refine ⟨by simp,?_⟩
  intro s pos stop
  omega

theorem Valid.replace (h : Valid L Q bits r t a) (same : ∀ s ≤ t, r' s = r s) :
    Valid L Q bits r' t a := by
  refine ⟨h.size,?_⟩
  intro s pos stop i hi div
  rw [Interval,same _ stop,same _ (Nat.sub_le _ _ |>.trans stop)]
  exact h.done _ pos stop _ hi div

theorem Valid.start (h : Valid L Q bits r t a) {x : Atlas}
    (move : Maps L (r t) (r (t+1)) x) (size : x.1.size ≤ Q) :
    Partial L Q bits r t 0 (a.push x) := by
  refine ⟨by simp [h.size],?_,?_⟩
  · intro s pos stop i hi div
    rw [entry_old a x (by rw [h.size]; exact slot_lt pos stop hi)]
    exact h.done _ pos stop _ hi div
  intro i hi _
  obtain rfl : i = 0 := by omega
  rw [show slot bits (t+1) 0 = a.size by simp [slot,h.size],entry_new]
  simpa [Interval] using And.intro move size

theorem Partial.next (h : Partial L Q bits r t j a) (x : Atlas)
    (ok : 2^(j+1) ∣ t+1 → Interval L Q r (t+1) (j+1) x) :
    Partial L Q bits r t (j+1) (a.push x) := by
  refine ⟨by rw [Array.size_push,h.size]; omega,?_,?_⟩
  · intro s pos stop i hi div
    rw [entry_old a x (by rw [h.size]; have := slot_lt pos stop hi; omega)]
    exact h.done _ pos stop _ hi div
  intro i hi div
  rcases hi.eq_or_lt with rfl|lt
  · rw [show slot bits (t+1) (j+1) = a.size by simp [slot,h.size],entry_new]
    exact ok div
  rw [entry_old a x (by simp [h.size,slot,lt])]
  exact h.row _ (by omega) div

theorem Partial.finish (h : Partial L Q bits r t bits a) :
    Valid L Q bits r (t+1) a := by
  refine ⟨by rw [h.size,Nat.succ_mul],?_⟩
  intro s pos stop i hi div
  rcases stop.eq_or_lt with rfl|lt
  · exact h.row _ hi div
  exact h.done _ pos (by omega) _ hi div

end GMP.Tour.History
