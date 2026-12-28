import GMP.Time.Search.Tournament

/-!
# The root names a genuine minimum

The same invariant admits one damaged parent during an update.
The root of a fully restored tournament is either empty or names
an occupied leaf of globally least priority.
-/

namespace GMP.Search.Tournament

structure Broken (B : ℕ) (f : Names) (a : Data) (j : ℕ) : Prop where
  size : a.size = 2*B
  leaf : ∀ k < B, get a (B+k) = item (f k) k
  links : ∀ k, 0 < k → k < B → k ≠ j → get a k = node a k

def Ready (B : ℕ) (f : Names) (a : Data) := 0 < B ∧ Broken B f a 0

def Minimum (B : ℕ) (f : Names) (c : Cell) :=
  (0 < c.1 → c.2 < B ∧ f c.2 = c.1) ∧
    (∀ i < B, 0 < f i → 0 < c.1 ∧ c.1 ≤ f i)

variable {B j i k : ℕ} {f : Names} {a : Data}

theorem blank_ready (h : 0 < B) : Ready B (fun _ => 0) (Array.replicate (2*B) empty) := by
  refine ⟨h,⟨by simp,?_,?_⟩⟩
  · intro k _
    simp [get_empty,item]
  intro k _ _ _
  simp [node,get_empty,win]

theorem Ready.link (r : Ready B f a) (lo : 0 < j) (hi : j < B) : get a j = node a j :=
  r.2.links _ lo hi lo.ne'

theorem Ready.climb (r : Ready B f a) (lo : 0 < j) (hi : j < 2*B) :
    leads (get a 1) (get a j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases one : j = 1
    · rw [one]; exact leads.refl _
    have pos : 0 < j/2 := by omega
    have top := ih (j/2) (by omega) pos (by omega)
    apply top.trans
    rw [r.link pos (by omega)]
    by_cases even : 2*(j/2) = j
    · unfold node
      rw [even]; exact leads_left _ _
    have odd : 2*(j/2)+1 = j := by omega
    unfold node
    rw [odd]; exact leads_right _ _

theorem Ready.descend {j : ℕ} (r : Ready B f a) (lo : 0 < j) (hi : j < 2*B) :
    ∃ k < B, get a j = item (f k) k := by
  by_cases internal : j < B
  · rw [r.link lo internal,node]
    rcases win_either (get a (2*j)) (get a (2*j+1)) with l|t
    · rw [l]
      exact Ready.descend r (j := 2*j) (by omega) (by omega)
    rw [t]
    exact Ready.descend r (j := 2*j+1) (by omega) (by omega)
  exact ⟨j-B,by omega,(by
    have := r.2.leaf (j-B) (by omega)
    rwa [Nat.add_sub_of_le (by omega : B ≤ j)] at this)⟩
termination_by 2*B-j
decreasing_by all_goals omega

theorem Ready.minimum (r : Ready B f a) : Minimum B f (peek a).1 := by
  change Minimum B f (get a 1)
  have pos := r.1
  constructor
  · obtain ⟨i,lt,w⟩ := r.descend (j := 1) (by decide) (by omega)
    rw [w,item]
    split
    · exact fun h => (Nat.lt_irrefl 0 h).elim
    exact fun _ => ⟨lt,rfl⟩
  intro i lt live
  have t := r.climb (j := B+i) (by omega) (by omega)
  rw [r.2.leaf i lt,item,ite_eq_right live.ne'] at t
  exact t live

theorem Minimum.hit {c : Cell} (h : Minimum B f c) (good : i < B) (live : 0 < f i) :
    c.2 < B ∧ 0 < f c.2 ∧ f c.2 = c.1 ∧ c.1 ≤ f i := by
  obtain ⟨positive,le⟩ := h.2 i good live
  obtain ⟨lt,eq⟩ := h.1 positive
  exact ⟨lt,positive.trans_eq eq.symm,eq,le⟩

end GMP.Search.Tournament

