import GMP.Near.Interface

/-!
# Nested physical clusters

The common ancestor test is also used with internal nodes. A strict
descendant lies in precisely one child, and any two incomparable
clusters have disjoint leaf intervals.
-/

namespace GMP.Near

open GMP.Cluster GMP.Cluster.Inorder

structure Physical (s : Store) (N K H : ℕ) : Prop extends Cluster.Layout s N K H where
  common : ∀ a, Valid K a → ∀ b, Valid K b → Common s K a b (lca s a b).1

variable {s : Store} {N K H i j a b e f : ℕ}

theorem physical {n : ℕ} {rows : Array Tree.Row} (h : Prepared n rows s H) :
    Physical s (2*n+1) (4*n+1) H := ⟨h.tree,h.lca⟩

theorem Physical.lift (h : Physical s N K H) (hi : Valid N i) : Valid K i := by
  have size := h.count
  have hn := h.positive
  exact ⟨hi.1,hi.2.trans (by omega)⟩

theorem Physical.deeper (h : Physical s N K H) (hi : Valid K i) (hj : Valid K j)
    (anc : ancestor s i j) (ne : i ≠ j) : (node s i).depth < (node s j).depth :=
  lt_of_not_ge (fun rev => ne (depth_eq h.toLayout hi hj anc rev))

theorem Physical.same (h : Physical s N K H) (hi : Valid K i) (hj : Valid K j)
    (a : ancestor s i j) (b : ancestor s j i) : i = j := by
  by_contra ne
  exact (h.deeper hi hj a ne).not_ge (h.deeper hj hi b (Ne.symm ne)).le

theorem Physical.branch (h : Physical s N K H) (hi : Valid K i) (hj : Valid K j)
    (anc : ancestor s i j) (ne : i ≠ j) : N < i := by
  by_contra! le
  have z := (zone_pos h.toLayout hj).up anc
  have eq := zone_leaf h.toLayout ⟨hi.1,le⟩ z
  exact ne ((order h.toLayout).injective hi hj eq.symm)

theorem Physical.either (h : Physical s N K H) (hi : Valid K i) (hj : Valid K j)
    (anc : ancestor s i j) (ne : i ≠ j) :
    ancestor s (node s i).left j ∨ ancestor s (node s i).right j := by
  have q := h.junction i (h.branch hi hj anc ne) hi.2
  have z := (zone_pos h.toLayout hj).up anc
  rcases lt_trichotomy (pos s j) (pos s i) with l|eq|r
  · exact .inl ((z.left q l).located h.toLayout q.left hj).contains
  · exact (ne ((order h.toLayout).injective hi hj eq.symm)).elim
  exact .inr ((z.right q r).located h.toLayout q.right hj).contains

theorem Physical.laminar (h : Physical s N K H) (ha : Valid K a) (hb : Valid K b) :
    ancestor s a b ∨ ancestor s b a ∨
      (node s a).past ≤ (node s b).first ∨ (node s b).past ≤ (node s a).first := by
  let i := (lca s a b).1
  have c : Common s K a b i := h.common a ha b hb
  by_cases eq : i = a
  · exact .inl (eq ▸ c.right)
  by_cases eq' : i = b
  · exact .inr (.inl (eq' ▸ c.left))
  have q := h.junction _ (h.branch c.valid ha c.left eq) c.valid.2
  have no (x) (hx : Valid K x) (lt : x < i) (inI : ancestor s i x)
      (l : ancestor s x a) (r : ancestor s x b) : False :=
    lt.ne (h.same hx c.valid (c.least _ hx l r) inI)
  refine .inr (.inr ?_)
  rcases h.either c.valid ha c.left eq with l|l <;>
    rcases h.either c.valid hb c.right eq' with r|r
  · exact (no _ q.left (q.left_lt h.toLayout c.valid) (q.left_inside h.toLayout) l r).elim
  · exact .inl ((l.2.trans_eq q.join).trans r.1)
  · exact .inr ((r.2.trans_eq q.join).trans l.1)
  exact (no _ q.right (q.right_lt h.toLayout c.valid) (q.right_inside h.toLayout) l r).elim

theorem Physical.comparable (h : Physical s N K H) (ha : Valid K a) (hb : Valid K b)
    (u : owns s a e) (v : owns s b e) : ancestor s a b ∨ ancestor s b a := by
  rcases h.laminar ha hb with p|p|p|p
  · exact .inl p
  · exact .inr p
  · exact (u.2.not_ge (p.trans v.1)).elim
  exact (v.2.not_ge (p.trans u.1)).elim

theorem Physical.start (h : Physical s N K H) (hi : Valid K i) :
    owns s i (node s i).first := ⟨le_rfl,(h.range _ hi).2.1⟩

theorem Physical.valid (h : Physical s N K H) (hi : Valid K i) (v : owns s i e) :
    Valid N e := by
  obtain ⟨l,_,r⟩ := h.range i hi
  exact ⟨l.trans v.1,Nat.le_of_lt_succ (v.2.trans_le r)⟩

theorem Physical.owns_leaf (h : Physical s N K H) (he : Valid N e) :
    owns s i e ↔ ancestor s i (leafNode s e).1 := by
  obtain ⟨v,eq⟩ := h.rank _ he
  simp only [ancestor,(h.leaf _ v).2.2,eq,owns,Node.owns]
  omega

theorem Physical.root (h : Physical s N K H) (he : Valid N e) :
    owns s K e := (h.owns_leaf he).mpr (h.all (h.lift (h.rank _ he).1))

theorem owns_between (l : owns s i e) (r : owns s i f) (a : e ≤ j) (b : j ≤ f) :
    owns s i j := ⟨l.1.trans a,b.trans_lt r.2⟩

end GMP.Near
