import GMP.Cluster.Inorder.Cover
import GMP.Cluster.RMQ.Min

/-!
# Range minima yield lowest common ancestors

Descend while both keys lie on the same side of the current fork.
The first fork separating them is a common ancestor with a key
between the two. Any minimum-depth position between the keys must
be this node, by the inorder interval and strict depth properties.
-/

namespace GMP.Cluster.Inorder

def score (s : Store) (i : ℕ) := (node s i).depth

variable {N K H i x y a b : ℕ} {s : Store} {v : Interval}

theorem separator (h : Layout s N K H) (hi : Valid K i)
    (u : Zone s i x) (w : Zone s i y) (le : x ≤ y) :
    ∃ j, Valid K j ∧ Zone s j x ∧ Zone s j y ∧ x ≤ pos s j ∧ pos s j ≤ y := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases le_or_gt i N with small|big
    · have v : Valid N i := ⟨hi.1,small⟩
      exact ⟨i,hi,u,w,(zone_leaf h v u).le,(zone_leaf h v w).ge⟩
    have q := h.junction i big hi.2
    rcases lt_or_ge y (pos s i) with l|r
    · exact ih _ (q.left_lt h hi) q.left (u.left q (le.trans_lt l)) (w.left q l)
    rcases lt_or_ge (pos s i) x with l|right
    · exact ih _ (q.right_lt h hi) q.right (u.right q l) (w.right q (l.trans_le le))
    exact ⟨i,hi,u,w,right,r⟩

theorem common (h : Layout s N K H) (ha : Valid K a) (hb : Valid K b)
    (z : RMQ.Minimum K (pos s) (score s) (pos s a) (pos s b + 1) v) :
    Common s K a b v.2 := by
  have u := (zone_pos h ha).up (h.all ha)
  have w := (zone_pos h hb).up (h.all hb)
  have low := z.low
  have high := Nat.le_of_lt_succ z.high
  obtain ⟨i,hi,l,r,left,right⟩ := separator h h.top_valid u w (low.trans high)
  have anc := (l.between r low high).located h hi z.valid
  have eq := depth_eq h hi z.valid anc.contains
    (z.least _ hi left (Nat.lt_succ_of_le right))
  subst i
  refine ⟨z.valid,(l.located h z.valid ha).contains,(r.located h z.valid hb).contains,?_⟩
  intro j hj c d
  exact ((((zone_pos h ha).up c).between ((zone_pos h hb).up d) low high).located
    h hj z.valid).contains

theorem swap (h : Common s K a b i) : Common s K b a i :=
  ⟨h.valid,h.right,h.left,fun _ hj l r => h.least _ hj r l⟩

end GMP.Cluster.Inorder
