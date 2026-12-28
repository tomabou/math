import GMP.Graph

/-!
# A labelled multigraph formulation of acyclicity

A cycle consists of a vertex-simple path and a fresh closing edge.
The path can be a point, so a loop is a cycle. A one-edge path can
be closed by a different occurrence with the same endpoints.
This proof of the leaf criterion uses longest paths and no linear algebra.
-/

namespace GMP.Instance

open Finset

variable {V P : Type*} [DecidableEq V] [DecidableEq P]
    (G : Instance V P) {e : P × Bool} {x y z : V}
    {U S : Finset (P × Bool)} {A : Finset V}

/-- Either orientation of a labelled edge occurrence. -/
def Joins (e : P × Bool) (x y : V) : Prop :=
  G.edge e = (x,y) ∨ G.edge e = (y,x)

/-- A path records its set of edge occurrences and its set of vertices.
Each step introduces a previously absent vertex and edge. -/
inductive SimplePath : Finset (P × Bool) → Finset V → V → V → Prop
  | point (x : V) : SimplePath ∅ {x} x x
  | step {x y z : V} {e : P × Bool} {U : Finset (P × Bool)} {A : Finset V} :
      G.Joins e x y → e ∉ U → x ∉ A → SimplePath U A y z →
      SimplePath (insert e U) (insert x A) x z

/-- A cycle uses the edge occurrences of the path and one more. -/
def HasCycle (S : Finset (P × Bool)) : Prop :=
  ∃ e U A x y, insert e U ⊆ S ∧ G.SimplePath U A x y ∧ e ∉ U ∧ G.Joins e y x

variable {G}

omit [DecidableEq V] [DecidableEq P] in
theorem Joins.flip (h : G.Joins e x y) : G.Joins e y x := Or.symm h

omit [DecidableEq P] in
theorem Joins.ends (h : G.Joins e x y) (v : V) :
    G.endsAt e v = (if x = v then 1 else 0) + (if y = v then 1 else 0) := by
  rcases h with h | h
  · simp [endsAt,h]
  · simp [endsAt,h,Nat.add_comm]

theorem SimplePath.first (p : G.SimplePath U A x y) : x ∈ A := by
  cases p with
  | point => simp
  | step => exact mem_insert_self ..

theorem SimplePath.prefix (p : G.SimplePath U A x y) (hz : z ∈ A) :
    ∃ T ⊆ U, ∃ B ⊆ A, G.SimplePath T B x z := by
  induction p with
  | point v =>
    have eq := mem_singleton.mp hz
    subst z
    exact ⟨_,Subset.rfl,_,Subset.rfl,.point v⟩
  | @step v w t f R W link fresh new p ih =>
    rcases mem_insert.mp hz with h | h
    · subst z
      exact ⟨∅,empty_subset _,{v},singleton_subset_iff.mpr (mem_insert_self ..),.point v⟩
    obtain ⟨T,hT,B,hB,q⟩ := ih h
    exact ⟨insert f T,insert_subset_insert f hT,insert v B,insert_subset_insert v hB,
      .step link (fun h => fresh (hT h)) (fun h => new (hB h)) q⟩

theorem degree_insert (G : Instance V P) (h : e ∉ U) (v : V) :
    G.degree (insert e U) v = G.endsAt e v + G.degree U v := by
  unfold degree
  rw [sum_insert h]

/-- The two endpoint slots complete the degree to two at each path vertex. -/
theorem SimplePath.degrees (p : G.SimplePath U A x y) (v : V) :
    G.degree U v + (if x = v then 1 else 0) + (if y = v then 1 else 0) =
      if v ∈ A then 2 else 0 := by
  induction p with
  | point a =>
    by_cases h : a = v
    · subst v
      simp [degree]
    simp [degree,h,Ne.symm h]
  | @step a w t f R W link fresh new p ih =>
    rw [degree_insert G fresh,link.ends]
    by_cases h : a = v
    · subst v
      rw [ite_eq_right new] at ih
      rw [ite_eq_left rfl,ite_eq_left (mem_insert_self ..)]
      omega
    simp only [ite_eq_right h,mem_insert,Ne.symm h,false_or]
    omega

theorem Forest.no_cycle (h : G.Forest S) : ¬G.HasCycle S := by
  rintro ⟨f,R,W,u,v,sub,p,fresh,close⟩
  obtain ⟨z,hz⟩ := h _ sub (insert_nonempty ..)
  rw [degree_insert G fresh,close.ends] at hz
  have d := p.degrees z
  by_cases hW : z ∈ W
  · rw [ite_eq_left hW] at d
    omega
  rw [ite_eq_right hW] at d
  omega

omit [DecidableEq P] in
private theorem outgoing (h : 0 < G.endsAt e x) : ∃ y, G.Joins e x y := by
  by_cases a : (G.edge e).1 = x
  · exact ⟨(G.edge e).2,Or.inl (by rw [← a])⟩
  have b : (G.edge e).2 = x := by
    by_contra ne
    simp [endsAt,a,ne] at h
  exact ⟨(G.edge e).1,Or.inr (by rw [← b])⟩

private theorem extend_at_first (p : G.SimplePath U A x z) (sub : U ⊆ S)
    (touched : 0 < G.degree S z) (none : ∀ v, G.degree S v ≠ 1) :
    ∃ e ∈ S, e ∉ U ∧ ∃ y, G.Joins e x y := by
  by_contra! h
  have same : G.degree U x = G.degree S x := by
    apply sum_subset sub
    intro f hf ne
    by_contra nz
    obtain ⟨y,hy⟩ := outgoing (Nat.pos_of_ne_zero nz)
    exact h f hf ne y hy
  have d := p.degrees x
  rw [ite_eq_left rfl,ite_eq_left p.first,same] at d
  by_cases hx : z = x
  · rw [ite_eq_left hx] at d
    rw [hx] at touched
    omega
  rw [ite_eq_right hx] at d
  exact none x (by omega)

/-- A longest path in a leafless family has a fresh edge at its first
vertex. That edge must lead back into the path. -/
theorem cycle_of_no_leaf (ne : S.Nonempty) (none : ∀ v, G.degree S v ≠ 1) :
    G.HasCycle S := by
  classical
  obtain ⟨e,he⟩ := ne
  let z := (G.edge e).1
  have touched : 0 < G.degree S z := by
    have positive : 0 < G.endsAt e z := by simp [z,endsAt]
    exact positive.trans_le (single_le_sum (f := fun f => G.endsAt f z)
      (fun _ _ => Nat.zero_le _) he)
  let paths := S.powerset.filter fun U => ∃ A x, G.SimplePath U A x z
  have has : ∅ ∈ paths :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),{z},z,.point z⟩
  obtain ⟨U,hu,best⟩ := exists_max_image paths Finset.card ⟨∅,has⟩
  obtain ⟨sub,A,x,p⟩ := mem_filter.mp hu
  have sub' := mem_powerset.mp sub
  obtain ⟨f,hf,fresh,y,link⟩ := extend_at_first p sub' touched none
  by_cases h : y ∈ A
  · obtain ⟨T,hT,B,_,q⟩ := p.prefix h
    exact ⟨f,T,B,x,y,insert_subset hf (Subset.trans hT sub'),q,
      (fun h => fresh (hT h)),link.flip⟩
  have longer : insert f U ∈ paths :=
    mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hf sub'),insert y A,y,
      .step link.flip fresh h p⟩
  have le := best _ longer
  rw [card_insert_of_notMem fresh] at le
  omega

theorem forest_iff_no_cycle (G : Instance V P) (S : Finset (P × Bool)) :
    G.Forest S ↔ ¬G.HasCycle S := by
  refine ⟨Forest.no_cycle,?_⟩
  intro avoid T sub ne
  by_contra! none
  obtain ⟨e,U,A,x,y,h,p,f,j⟩ := cycle_of_no_leaf ne none
  exact avoid ⟨e,U,A,x,y,Subset.trans h sub,p,f,j⟩

end GMP.Instance
