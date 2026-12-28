import GMP.Near.Geo.Progress

/-!
# Rank order within a block

Insertion numbers break ties even when every scalar coordinate
of two entries is equal. A query with tie breaker zero counts
precisely the entries strictly below its threshold.
-/

namespace GMP.Near.Geo

abbrev Key := ℕ × ℕ

def key (x : ℕ → ℕ) (j : ℕ) : Key := (x j,j)

def less (a b : Key) :=
  decide (a.1 < b.1) || decide (a.1 = b.1) && decide (a.2 < b.2)

theorem less_iff {a b : Key} : less a b = true ↔ a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2 := by
  simp [less]

variable {a b c : Key} {x : ℕ → ℕ} {i j : ℕ}

theorem trans (l : less a b = true) (r : less b c = true) : less a c = true := by
  simp only [less_iff] at *
  omega

theorem weak (l : less a b = true) (r : less c b ≠ true) : less a c = true := by
  have no := mt less_iff.mpr r
  rw [less_iff] at l ⊢
  omega

theorem less_ne (a : Key) : less a a ≠ true := by simp [less_iff]

theorem ordered (x : ℕ → ℕ) (ne : i ≠ j) :
    less (key x i) (key x j) = true ∨ less (key x j) (key x i) = true := by
  simp only [less_iff,key]
  omega

namespace Block

def points (u : Block) := Finset.Ico (start u) (stop u)
def below (u : Block) (x : ℕ → ℕ) (a : Key) :=
  (points u).filter (fun j => less (key x j) a = true)
def rank (u : Block) (x : ℕ → ℕ) (a : Key) := (below u x a).card
def place (u : Block) (x : ℕ → ℕ) (j : ℕ) := rank u x (key x j)

variable {u : Block}

theorem mem_points : i ∈ points u ↔ member u i := Finset.mem_Ico

theorem size (u : Block) : (points u).card = length u := by
  rw [points,Nat.card_Ico,width,Nat.add_sub_cancel_left]

theorem mem_below : i ∈ below u x a ↔ member u i ∧ less (key x i) a = true :=
  Finset.mem_filter.trans (and_congr mem_points Iff.rfl)

theorem rank_le (u : Block) (x : ℕ → ℕ) (a : Key) : rank u x a ≤ length u :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (size u)

theorem before (hi : member u i) :
    place u x i < rank u x a ↔ less (key x i) a = true := by
  constructor
  · intro h
    by_contra no
    have sub : below u x a ⊆ below u x (key x i) := by
      intro j hj
      obtain ⟨m,l⟩ := mem_below.mp hj
      exact mem_below.mpr ⟨m,weak l no⟩
    exact h.not_ge (Finset.card_le_card sub)
  intro l
  unfold place rank
  apply Finset.card_lt_card
  constructor
  · intro j hj
    obtain ⟨m,t⟩ := mem_below.mp hj
    exact mem_below.mpr ⟨m,trans t l⟩
  intro sub
  have m : i ∈ below u x (key x i) := sub (mem_below.mpr ⟨hi,l⟩)
  exact less_ne _ (mem_below.mp m).2

theorem place_lt (x : ℕ → ℕ) (hi : member u i) : place u x i < length u := by
  have lt : less (key x i) (x i+1,0) = true := less_iff.mpr (Or.inl (Nat.lt_succ_self _))
  exact ((before hi).mpr lt).trans_le (rank_le ..)

theorem strict_iff (hi : member u i) {t : ℕ} : place u x i < rank u x (t,0) ↔ x i < t := by
  simpa only [less_iff,key,Nat.not_lt_zero,and_false,or_false] using
    (before (x := x) (a := (t,0)) hi)

end Block
end GMP.Near.Geo
