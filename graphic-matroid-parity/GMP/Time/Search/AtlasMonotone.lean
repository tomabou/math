import GMP.Time.Search.AtlasBits

/-!
# A score changes only when new marks enter
-/

namespace GMP.Search.Atlas

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

variable {s : GMP.Cluster.Store} {p : Tree} {K N H i j e : ℕ}

variable {a : Four} {u v : ℕ}

theorem sum_le {x y : Four} (q : ∀ t < 4, item x t ≤ item y t) :
    total x ≤ total y ∧ (total x = total y → x = y) := by
  have a : x.1 ≤ y.1 := q 0 (by decide)
  have b : x.2.1 ≤ y.2.1 := q 1 (by decide)
  have c : x.2.2.1 ≤ y.2.2.1 := q 2 (by decide)
  have d : x.2.2.2 ≤ y.2.2.2 := q 3 (by decide)
  unfold total
  exact ⟨by omega,fun h => Prod.ext (by omega) (Prod.ext (by omega) (Prod.ext (by omega) (by omega)))⟩

theorem flags_le (h : ∀ e, regionAt s p i e → regionAt s p j e) (a : Four) :
    total (flags s p a i) ≤ total (flags s p a j) ∧
    (total (flags s p a i) = total (flags s p a j) → flags s p a i = flags s p a j) := by
  apply sum_le
  intro t _
  by_cases yes : item (flags s p a i) t = 1
  · have q := tested.mpr (show noted s p a j t from h _ (tested.mp yes))
    exact yes.trans_le q.ge
  have := binary s p a i t
  omega

theorem score_eq (a : Four) (s : Store) {p : Tree} (u : p.node i) :
    score s p a i = (total (flags s p a i),least (flags s p a i)) :=
  ite_eq_right u.1.ne'

theorem score_bounds (u : p.node i) (m : marked s p a i) :
    1 ≤ (score s p a i).1 ∧ (score s p a i).1 ≤ 4 := by
  rw [score_eq _ _ u]
  exact bounds m

theorem score_le (a : Four) (r : p.node i) (w : p.node j)
    (h : ∀ e, regionAt s p i e → regionAt s p j e) :
    (score s p a i).1 ≤ (score s p a j).1 ∧
      ((score s p a i).1 = (score s p a j).1 → flags s p a i = flags s p a j) := by
  rw [score_eq _ _ r,score_eq _ _ w]
  exact flags_le h a

theorem leader_eq (u : p.node i) (m : marked s p a i) :
    (score s p a i).2 < 4 ∧ noted s p a i (score s p a i).2 := by
  rw [score_eq _ _ u]
  exact leader m

end GMP.Search.Atlas

