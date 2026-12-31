import Rank2.Certificate

/-! The least incidence vector, with false preceding true in index order.
At a forced bit even the entire remaining suffix cannot replace this bit. -/
set_option autoImplicit false
noncomputable section
namespace Rank2
variable {n p m : ℕ} {K : Type} [Field K]

namespace Support

def front (s : Support m) (i : Fin m) : Support m :=
  fun j => if j < i then s j else decide (i < j)

theorem le_front {s t : Support m} {i : Fin m}
    (h : ∀ j, j < i → t j = s j) (hi : t i = false) : t ≤ front s i := by
  intro j
  rcases lt_trichotomy j i with hj|rfl|hj
  · simp [front,hj,h j hj]
  · simp [front,hi]
  · simp [front,hj,not_lt.mpr hj.le]

theorem drop_le_front (s : Support m) (i : Fin m) : drop s i ≤ front s i :=
  le_front (fun _ hj => by simp [drop,hj.ne]) (drop_self _ _)

def Precedes (s t : Support m) : Prop :=
  ∀ i, (∀ j, j < i → s j = t j) → s i ≤ t i

theorem Precedes.antisymm {s t : Support m} (h : Precedes s t) (k : Precedes t s) :
    s = t := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih => exact le_antisymm (h i ih) (k i (fun j hj => (ih j hj).symm))

end Support
namespace Pencil
variable {a : Data n p m K} {s t : Support m}
attribute [local irreducible] rank

def First (a : Data n p m K) (s : Support m) : Prop :=
  rank a s = rank a (Support.all m) ∧
  ∀ i, s i = true → rank a (Support.front s i) < rank a (Support.all m)

theorem First.optimal (h : First a s) : Optimal a s :=
  ⟨h.1,fun i hi => lt_of_le_of_lt (rank_mono a (Support.drop_le_front s i)) (h.2 i hi)⟩

theorem Optimal.first_empty (h : Optimal a s) (he : n = 0 ∨ p = 0) : First a s := by
  refine ⟨h.1,fun i hi => ?_⟩
  have h₀ : rank a (Support.all m) ≤ 0 := by
    unfold rank fracRank
    rcases he with h|h
    · exact (Matrix.rank_le_card_height _).trans (by simp [h])
    · exact (Matrix.rank_le_card_width _).trans (by simp [h])
  exact ((Nat.not_lt_zero _) ((h.2 i hi).trans_le h₀)).elim

theorem First.least (h : First a s) (ht : rank a t = rank a (Support.all m)) :
    Support.Precedes s t := by
  intro i he
  cases hs : s i
  · simp
  cases hi : t i
  · have hl := Support.le_front (s := s) (fun j hj => (he j hj).symm) hi
    exact ((h.2 i hs).not_ge (ht.ge.trans (rank_mono a hl))).elim
  · exact le_rfl

theorem First.unique (h : First a s) (k : First a t) : s = t :=
  (h.least k.1).antisymm (k.least h.1)

theorem first_iff :
    First a s ↔ rank a s = rank a (Support.all m) ∧
      ∀ t, rank a t = rank a (Support.all m) → Support.Precedes s t := by
  refine ⟨fun h => ⟨h.1,fun _ => h.least⟩,?_⟩
  rintro ⟨hs,h⟩
  refine ⟨hs,fun i hi => ?_⟩
  apply lt_of_le_of_ne (rank_mono a (Support.le_all _))
  intro he
  have hh := h _ he i (fun j hj => by simp [Support.front,hj])
  exact (by decide : ¬true ≤ false) (by simpa [hi,Support.front] using hh)

end Pencil
end Rank2
