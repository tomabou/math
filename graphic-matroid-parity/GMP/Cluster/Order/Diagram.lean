import GMP.Cluster.Order.Scan

/-!
# Reading the completed records

The stored interval of either child partitions the parent interval
at a common point. Its depth and its remaining height sum to at
most the number of rounds charged by the contraction.
-/

namespace GMP.Cluster.Order

open GMP.Cluster.Rake

structure Diagram (N H : ℕ) (f : Shape) (p : Journal) (m : Table) : Prop where
  tree : Complete N H f p
  placed : Ready N p m 0

structure Aligned (N H : ℕ) (p : Journal) (m : Table) (i : ℕ) : Prop where
  left : (atNode m i).left = (p i).left
  right : (atNode m i).right = (p i).right
  top : (atNode m i).boundaryA = (p i).band.top
  low : (atNode m i).boundaryB = (p i).band.low
  first : 1 ≤ (atNode m i).first
  past : (atNode m i).past ≤ N+1
  size : (atNode m i).past = (atNode m i).first + (p i).size
  height : (atNode m i).depth + (p i).height ≤ H
  support : (p i).band.region ⊆ (p (limit N)).band.region

variable {N H i j : ℕ} {p : Journal} {m : Table} {f : Shape}

theorem descend (t : Complete N H f p) {P : ℕ → Prop}
    (root : P (limit N)) (step : ∀ j, Valid (limit N) j → N < j → P j →
      P (p j).left ∧ P (p j).right)
    (hi : Valid (limit N) i) : P i := by
  generalize eq : limit N-i = r
  induction r using Nat.strong_induction_on generalizing i with
  | h r ih =>
    rcases hi.2.eq_or_lt with eq'|lt
    · exact eq' ▸ root
    obtain ⟨j,less,mem,own⟩ := t.father hi.1 lt
    obtain ⟨lo,up⟩ := Finset.mem_Ioc.mp mem
    have v := (t.internal mem).1
    have a := step j v lo (ih _ (show limit N-j < r by omega) v rfl)
    exact own.elim (fun same => same ▸ a.1) (fun same => same ▸ a.2)

theorem Diagram.children (d : Diagram N H f p m) (big : N < i) (upper : i ≤ limit N) :
    Children p m i := d.placed.children i big upper ((Nat.zero_le _).trans_lt big)

theorem Diagram.aligned (d : Diagram N H f p m) (hi : Valid (limit N) i) :
    Aligned N H p m i := by
  refine descend d.tree (P := Aligned N H p m) ?_ ?_ hi
  · have ht := d.tree.height _ d.tree.top
    have w := d.tree.width
    constructor <;> first
      | exact Set.Subset.rfl
      | rw [d.placed.root]; simp [Order.placed,Page.code,Node.left,Node.right,Node.boundaryA,
          Node.boundaryB,Node.first,Node.past,Node.depth,w] <;> omega
  intro j v big ok
  have q := d.tree.catalog.fork j big v.2
  have copy := d.children big v.2
  have sz := ok.size.trans (congrArg ((atNode m j).first + ·) q.size)
  have prev := ok.first
  have last := ok.past
  have h := ok.height
  have ll := q.belowL
  have rr := q.belowR
  constructor
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> first
      | rw [copy.left]; first
        | rfl
        | change 1 ≤ (atNode m j).first; exact prev
        | change (atNode m j).first + (p (p j).left).size ≤ N+1; omega
        | change (atNode m j).depth+1 + (p (p j).left).height ≤ H; omega
      | exact fun _ mem => ok.support (q.union.symm ▸ Or.inl mem)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> first
    | rw [copy.right]; first
      | rfl
      | change 1 ≤ (atNode m j).first + (p (p j).left).size; omega
      | change (atNode m j).first + (p (p j).left).size + (p (p j).right).size ≤ N+1; omega
      | change (atNode m j).depth+1 + (p (p j).right).height ≤ H; omega
    | exact fun _ mem => ok.support (q.union.symm ▸ Or.inr mem)

theorem Diagram.range (d : Diagram N H f p m) (hi : Valid (limit N) i) :
    1 ≤ (atNode m i).first ∧ (atNode m i).first < (atNode m i).past ∧
      (atNode m i).past ≤ N+1 := by
  have a := d.aligned hi
  exact ⟨a.first,a.size.symm ▸ Nat.lt_add_of_pos_right (d.tree.catalog.positive i hi),a.past⟩

theorem Diagram.split (d : Diagram N H f p m) (big : N < i) (upper : i ≤ limit N) :
    (atNode m (p i).left).first = (atNode m i).first ∧
    (atNode m (p i).left).past = (atNode m (p i).right).first ∧
    (atNode m (p i).right).past = (atNode m i).past := by
  have q := d.tree.catalog.fork _ big upper
  have copy := d.children big upper
  rw [copy.left,copy.right]
  refine ⟨rfl,rfl,?_⟩
  change (atNode m i).first + (p (p i).left).size + (p (p i).right).size = _
  rw [Nat.add_assoc,← q.size]
  exact (d.aligned ⟨(Nat.zero_le _).trans_lt big,upper⟩).size.symm

theorem Diagram.link (d : Diagram N H f p m) (hi : Valid (limit N) i) (pos : 0 < j)
    (own : (p i).owns j) :
    (atNode m j).parent = i ∧ (atNode m j).depth = (atNode m i).depth+1 := by
  have big : N < i := by
    by_contra! le
    have leaf := d.tree.catalog.leaf i ⟨hi.1,le⟩
    exact own.elim (fun l => pos.ne (leaf.left.symm.trans l))
      (fun r => pos.ne (leaf.right.symm.trans r))
  have cp := d.children big hi.2
  rcases own with l|r
  · rw [← l,cp.left]; exact ⟨rfl,rfl⟩
  rw [← r,cp.right]; exact ⟨rfl,rfl⟩

end GMP.Cluster.Order
