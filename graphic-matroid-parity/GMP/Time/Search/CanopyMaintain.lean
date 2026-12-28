import GMP.Time.Search.CanopyProper

/-!
# The five-child operation preserves parent and sibling navigation
-/

namespace GMP.Search.Canopy

open GMP.Cost GMP.Queries.Digit

namespace Tree

variable {p : Tree} {v : Plan} {i j k : ℕ}

theorem base_old (a : j < p.count) (n : i ≠ j) : (p.split i v).base j = p.base j := by
  rw [base,inherited a n]; rfl

theorem base_new (a : j < 5) : (p.split i v).base (p.count+j) = 0 := by
  rw [base,entered _ _ _ a]

theorem parent_new (a : j < 5) : (p.split i v).parent (p.count+j) = i := by
  rw [parent,entered _ _ _ a]

theorem depth_new (a : j < 5) : (p.split i v).depth (p.count+j) = p.depth i+1 := by
  rw [depth,entered _ _ _ a]

theorem shape_new (a : j < 5) :
    (p.split i v).shape (p.count+j) = part v.1 j := by
  rw [shape,entered _ _ _ a]

theorem Proper.split (w : p.Proper) (u : p.leaf i) (v : Plan) : (p.split i v).Proper := by
  obtain ⟨a,d⟩ := u
  have h := a.2
  have pos := a.1
  have one := w.one
  constructor
  · rw [split_count]; omega
  · exact (inherited (pos.trans h) pos.ne').trans w.zero
  · intro j b
    rcases cases_node b with q|⟨t,z,rfl⟩
    · rw [parent_old q.2]
      exact w.smaller _ q
    rw [parent_new z]
    omega
  · intro j b
    rcases cases_node b with q|⟨t,z,rfl⟩
    · rw [parent_old q.2]
      exact w.root _ q
    rw [parent_new z]
    omega
  · intro j b
    rcases cases_node b with q|⟨t,z,rfl⟩
    · rw [depth_old q.2,parent_old q.2,depth_old (w.closed _ q.2),w.rank _ q]
    rw [depth_new z,parent_new z,depth_old h]
  · intro j b
    rw [split_count]
    rcases cases_node b with q|⟨t,z,rfl⟩
    · by_cases e : i = j
      · subst j
        rw [base_split h]
        omega
      rw [base_old q.2 e]
      exact fun o => (w.bound _ q o).trans (Nat.le_add_right ..)
    rw [base_new z]
    omega
  intro j k x y
  rcases cases_node x with r|⟨t,z,rfl⟩
  · rcases cases_node y with b|⟨q,m,rfl⟩
    · rw [parent_old b.2,w.family _ _ r b]
      unfold Tree.child
      by_cases e : i = j
      · subst j
        rw [d,base_split h]
        have := b.2
        omega
      rw [base_old r.2 e]
    rw [parent_new m,Tree.child]
    by_cases e : i = j
    · subst j
      rw [base_split h]
      omega
    rw [base_old r.2 e]
    have := w.bound _ r
    omega
  rw [Tree.child,base_new z]
  rcases cases_node y with b|⟨q,m,rfl⟩
  · rw [parent_old b.2]
    have := w.closed _ b.2
    omega
  rw [parent_new m]
  omega

end Tree

end GMP.Search.Canopy

