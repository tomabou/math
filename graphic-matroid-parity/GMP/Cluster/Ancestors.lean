import GMP.Cluster.Spec

/-!
# Basic order properties of stored clusters
-/

namespace GMP.Cluster

variable {N K H i j a b c e : ℕ} {s : Store}

theorem ancestor.refl (s : Store) (i : ℕ) : ancestor s i i := ⟨le_rfl,le_rfl⟩

theorem ancestor.trans (h : ancestor s a b) (g : ancestor s b c) : ancestor s a c :=
  ⟨h.1.trans g.1,g.2.trans h.2⟩

theorem ancestor.owns (h : ancestor s a b) (t : Cluster.owns s b e) : Cluster.owns s a e :=
  ⟨h.1.trans t.1,t.2.trans_le h.2⟩

theorem Layout.before (h : Layout s N K H) (hi : Valid K i)
    (hj : Valid K j) (hit : branchAt s i j) : j < i := by
  have eq := (h.below _ hi _ hj hit).1
  rcases hj.2.eq_or_lt with same|lt
  · rw [same,h.origin.2] at eq
    exact (Nat.ne_of_lt hi.1 eq).elim
  exact (h.above j hj.1 lt).1.trans_eq eq

theorem Split.left_lt (q : Split s K i) (h : Layout s N K H) (hi : Valid K i) :
    (node s i).left < i := h.before hi q.left (.inl rfl)

theorem Split.right_lt (q : Split s K i) (h : Layout s N K H) (hi : Valid K i) :
    (node s i).right < i := h.before hi q.right (.inr rfl)

theorem Split.left_inside (q : Split s K i) (h : Layout s N K H) :
    ancestor s i (node s i).left := by
  have a := (h.range _ q.right).2.1
  exact ⟨q.first.ge,(q.join.trans_lt a).le.trans_eq q.past⟩

theorem Split.right_inside (q : Split s K i) (h : Layout s N K H) :
    ancestor s i (node s i).right := by
  have a := (h.range _ q.left).2.1
  exact ⟨(q.first.symm.trans_lt a).le.trans_eq q.join,q.past.le⟩

theorem Split.children (q : Split s K i) (h : Layout s N K H) (e : ℕ) :
    owns s i e ↔ owns s (node s i).left e ∨ owns s (node s i).right e := by
  simp only [owns,Node.owns,q.first,q.join,q.past]
  have l := (q.left_inside h).2
  have r := (q.right_inside h).1
  have j := q.join
  omega

theorem Layout.top_valid (h : Layout s N K H) : Valid K K := by
  have := h.positive
  rw [h.count]
  constructor <;> omega

theorem Layout.all (h : Layout s N K H) (hi : Valid K i) : ancestor s K i := by
  have fst : (node s K).first = 1 := congrArg Prod.fst h.full
  have past : (node s K).past = N+1 := congrArg Prod.snd h.full
  have v := h.range i hi
  exact ⟨fst.trans_le v.1,v.2.2.trans_eq past.symm⟩

theorem Layout.split_lt (h : Layout s N K H) (hi : Valid K i) (big : N < i) :
    (node s i).left < i ∧ (node s i).right < i := by
  have q := h.junction _ big hi.2
  exact ⟨q.left_lt h hi,q.right_lt h hi⟩

end GMP.Cluster
