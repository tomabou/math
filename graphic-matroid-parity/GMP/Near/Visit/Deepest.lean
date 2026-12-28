import GMP.Near.Visit.Labels

/-!
# Why the event set is sufficient

Below any retained node with a marked descendant, the event for
the first and last marked ranks covers all its marked descendants.
The deepest event on the route to a target rank therefore exposes
the target in a terminal, a full child or a mark-free strip.
-/

namespace GMP.Near.Visit

open GMP.Cluster GMP.Near.Sample GMP.Near.Virtual GMP.Near.Route GMP.Near.Digits

variable {x : Frame} {R K b u v i j e f r : ℕ} {t : Book}

theorem Index.span (q : Index x R b t) (h : Route.Ready x R K) (w : Here x t.1 u)
    (has : Touched x t.2.1 b (full u)) :
    ∃ j ≤ b*b, Above x.s x.a u (vertex b t j) ∧
      ∀ i < b, ownsAt x.s x.a u (atRank t.2.1 i) →
        ownsAt x.s x.a (vertex b t j) (atRank t.2.1 i) := by
  classical
  let A := (Finset.range b).filter fun i => ownsAt x.s x.a u (atRank t.2.1 i)
  obtain ⟨i,hi,hit⟩ := has
  have ne : A.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,(full_iff h).mp hit⟩⟩
  obtain ⟨l,hl,first⟩ := Finset.exists_min_image A (atRank t.2.1) ne
  obtain ⟨r,hr,last⟩ := Finset.exists_max_image A (atRank t.2.1) ne
  obtain ⟨low,left⟩ := Finset.mem_filter.mp hl
  obtain ⟨high,right⟩ := Finset.mem_filter.mp hr
  have lt := Finset.mem_range.mp low
  have gt := Finset.mem_range.mp high
  have p := q.pair h lt gt
  refine ⟨l*b+r,(pair_lt lt gt).le,p.least w left right,?_⟩
  intro k hk yes
  have mem : k ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk,yes⟩
  exact owns_between p.left p.right (first _ mem) (last _ mem)

theorem Index.deepest (q : Index x R b t) (h : Route.Ready x R K) (hi : Valid x.N i) :
    ∃ j ≤ b*b, ownsAt x.s x.a (vertex b t j) i ∧
      ∀ k ≤ b*b, ownsAt x.s x.a (vertex b t k) i →
        x.dep (vertex b t k) ≤ x.dep (vertex b t j) := by
  classical
  let S := (Finset.range (b*b+1)).filter fun j => ownsAt x.s x.a (vertex b t j) i
  have ne : S.Nonempty := ⟨b*b,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (Nat.lt_succ_self _),q.root h hi⟩⟩
  obtain ⟨j,hj,best⟩ := Finset.exists_max_image S (fun a => x.dep (vertex b t a)) ne
  have mem := Finset.mem_filter.mp hj
  exact ⟨j,Nat.le_of_lt_succ (Finset.mem_range.mp mem.1),mem.2,fun k hk hit =>
    best k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk),hit⟩)⟩

theorem Here.child (w : Here x r u) (h : Route.Ready x R K)
    {d : Bool} (pos : 0 < x.down u d) :
    Here x r (x.down u d) ∧ Strict x.s x.a u (x.down u d) := by
  have p := ((h.tree.get pos).mp rfl).1
  have anc := (p.upper h.tree.toLinked).2
  exact ⟨⟨p.1,anc.1.1.symm.trans w.2⟩,anc⟩

theorem Index.strip (q : Index x R b t) (h : Route.Ready x R K) (w : Here x t.1 u)
    (pos : ownsAt x.s x.a v i) (below : Strict x.s x.a u v)
    (maximal : ∀ k ≤ b*b, ownsAt x.s x.a (vertex b t k) i →
       x.dep (vertex b t k) ≤ x.dep u)
    (has : Touched x t.2.1 b (full v)) :
    ∃ j ≤ b*b, Above x.s x.a v (vertex b t j) ∧ Strip x v (vertex b t j) i ∧
      ∀ k < b, ¬Strip x v (vertex b t j) (atRank t.2.1 k) := by
  have live := pos.live h.tree.reg
  have here : Here x t.1 v := ⟨live,below.1.1.symm.trans w.2⟩
  obtain ⟨j,hj,anc,all⟩ := q.span h here has
  refine ⟨j,hj,anc,⟨pos,?_⟩,fun k hk a => a.2 (all k hk a.1)⟩
  intro own
  have lt := (h.tree.chain w.1 live below).1
  have le := h.tree.le_depth live (q.event h hj).1 anc
  exact (lt.trans_le le).not_ge (maximal j hj own)

end GMP.Near.Visit
