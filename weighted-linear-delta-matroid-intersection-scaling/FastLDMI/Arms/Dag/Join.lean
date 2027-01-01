import FastLDMI.Arms.Dag.Paint

/-! # Inputs and failed comparisons. An empty later coalition is a
temporary column, not a new permanent color. -/
open Finset
namespace FastLDMI.Arms.Dag
open Col

variable {I K : Type} [LinearOrder I] [Field K]
    {M : I → Col I K} {x y z u v p : Col I K}
    {s t w r A L J : Finset I} {i j k a : I} {φ : I → I}

structure Matchup (M : I → Col I K) (A L : Finset I) (φ : I → I)
    (s : Finset I) (i : I) (x : Col I K) (t : Finset I) (j : I) : Prop where
  paint : Paint M A L φ
  late : Hold M A L φ s i x
  early : Root M A L φ t j
  sep : Disjoint s t
  order : j ≤ i

/-- Joining after an unsuccessful comparison. Either side may come
first, so the conditions are symmetric in the two arguments. -/
structure Joined (M : I → Col I K) (A L : Finset I) (φ : I → I)
    (s : Finset I) (i : I) (x : Col I K) (t : Finset I) (j : I) (y : Col I K)
    (w : Finset I) (k : I) : Prop where
  root : Root M A L φ w k
  left : s ⊆ w
  right : t ⊆ w
  first : Ratio (L \ w) (M k) x
  second : Ratio (L \ w) (M k) y
  extra : ∀ a ∈ w, a ∉ s → a ∉ t → φ a < max i j

theorem Joined.swap (b : Joined M A L φ s i x t j y w k) :
    Joined M A L φ t j y s i x w k :=
  ⟨b.root,b.right,b.left,b.second,b.first,fun _ z m n =>
    (b.extra _ z n m).trans_eq (max_comm i j)⟩

theorem Joined.trim (b : Joined M A L φ s i x t j y w k) (u : J ⊆ L) :
    Joined M A J φ s i x t j y w k :=
  ⟨b.root.trim u,b.left,b.right,b.first.sub (sdiff_subset_sdiff u Subset.rfl),
    b.second.sub (sdiff_subset_sdiff u Subset.rfl),b.extra⟩

theorem Matchup.trim (b : Matchup M A L φ s i x t j) (u : J ⊆ L) (n : A ⊆ J) :
    Matchup M A J φ s i x t j :=
  ⟨b.paint.trim u n,b.late.trim u,b.early.trim u,b.sep,b.order⟩

theorem Root.expand (b : Paint M A L φ) (h : Root M A L φ t j)
    (l : Hold M A L φ s i x) (m : j ≤ i)
    (v : Ratio (L \ (s ∪ t)) (M j) x) :
    Root M A L φ (s ∪ t) j := by
  have a := union_subset l.subset h.subset
  have u (r) (z : r ∈ s ∪ t) : j ≤ r :=
    (mem_union.mp z).elim (fun n => m.trans (l.ge _ n)) (h.ge _)
  have o := mem_union_right s h.mem
  refine ⟨⟨⟨a,fun _ p => b.active _ (a p),?_,h.reach,
    fun _ z => b.upper _ _ (u _ z)⟩,l.closed.union h.closed,u,h.low,fun _ => ⟨rfl,o⟩⟩,o⟩
  intro d n
  rcases mem_union.mp n with e|e
  · exact v.follow ((l.ratio _ e).sub (sdiff_subset_sdiff Subset.rfl subset_union_left))
  exact (h.ratio _ e).sub (sdiff_subset_sdiff Subset.rfl subset_union_right)

theorem Matchup.combine (b : Matchup M A L φ s i x t j)
    (n : Ratio (L \ (s ∪ t)) (M j) x) :
    Joined M A L φ s i x t j (M j) (s ∪ t) j :=
  ⟨b.early.expand b.paint b.late b.order n,subset_union_left,subset_union_right,
    n,Ratio.refl _ _,fun _ z k l => ((mem_union.mp z).elim k l).elim⟩

theorem Matchup.finish (b : Matchup M A L φ s i x t j)
    (n : Ratio L (M j) (x.mask t)) :
    Joined M A L φ s i x t j (M j) (s ∪ t) j := by
  exact b.combine (n.mask sdiff_subset
    (disjoint_left.mpr fun _ z y => (mem_sdiff.mp z).2 (mem_union_right _ y)))

theorem Matchup.off (b : Matchup M A L φ s i x t j)
    (l : Last L (x.mask t) (M j) k) :
    k ∉ s ∧ k ∉ t ∧ k < i := by
  have o : k < i := by
    rcases l.2.1 with v|v
    · exact b.late.low k l.1 (fun h => v (by simp [Col.mask,h]))
    exact (b.early.low k l.1 v).trans_le b.order
  exact ⟨fun z => o.not_ge (b.late.ge _ z),fun z => l.2.1.elim
    (fun v => v (if_pos z)) (fun v => v (b.early.off _ z)),o⟩

theorem Matchup.less (b : Matchup M A L φ s i x t j)
    (m : s.Nonempty) : j < i :=
  lt_of_le_of_ne b.order (fun h => disjoint_left.mp b.sep (b.late.orig m).2
    (h ▸ b.early.mem))

theorem Matchup.quiet (b : Matchup M A L φ s i x t j)
    (l : Quiet L (x.mask t) (M j)) (z : x.f * (M j).e - (M j).f * x.e = 0) :
    Joined M A L φ s i x t j (M j) (s ∪ t) j := by
  have h : (M j).f ≠ 0 := b.early.reach.resolve_right (by
    rintro ⟨a,k,e⟩;exact e (l _ (b.paint.sub k)).2)
  apply b.finish
  refine ⟨x.f / (M j).f,(div_mul_cancel₀ _ h).symm,?_,?_⟩
  · change x.e = _
    rw [div_mul_eq_mul_div,eq_div_iff h]
    linear_combination -z
  intro v k
  rw [(l v k).1,(l v k).2,mul_zero]

end FastLDMI.Arms.Dag
