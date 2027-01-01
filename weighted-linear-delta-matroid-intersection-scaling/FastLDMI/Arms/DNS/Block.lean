import FastLDMI.Arms.DNS.Implication
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Component invariants and successful termination -/

variable {G : Gauge V} {P Q : Pin V} {l r : List V}
    {p q : Option V} {T : Seg V}


structure Block (h : V → V) (B : Matrix V V K) (G : Gauge V) (l : List V) (P : Pin V) : Prop where
  together : G.together l
  allowed : G.allowed l P.role
  tasks : ∀ i ∈ l, G.tasks i P.need
  mates : ∀ i ∈ l, ∀ j, h j = h i → j ∈ l ++ P.need
  rows : ∀ i ∈ l, Projects G.space (l ++ P.need) (B i) (ray B P.role)
  width : P.need.length + G.cap ≤ 2*G.cap*l.length

namespace Block

omit [DecidableEq V] in
theorem pop (g : Block h B G l ⟨p,i :: r⟩) (m : i ∈ l) : Block h B G l ⟨p,r⟩ := by
  have y : ∀ x ∈ l ++ i :: r, x ∈ l ++ r := by
    intro x w
    simp only [List.mem_append,List.mem_cons] at *
    rcases w with a|rfl|a
    · exact .inl a
    · exact .inl m
    exact .inr a
  refine ⟨g.together,g.allowed,?_,?_,?_,?_⟩
  · intro j a x b
    exact g.tasks j a x (List.mem_cons_of_mem _ b)
  · intro j a x b
    exact y x (g.mates _ a _ b)
  · exact fun _ u => (g.rows _ u).weaken y
  have v := g.width
  simp only [List.length_cons] at *
  omega

theorem success (g : Block h B G l ⟨p,[]⟩) (a : 0 < l.length) (m : l.toFinset ⊂ G.space) :
    Side h B G.space l.toFinset := by
  have w : ∀ i, ∃ c : K, i ∈ l.toFinset → ∀ j ∈ G.space \ l.toFinset,
      B i j = c * ray B p j := by
    intro i
    by_cases q : i ∈ l
    · obtain ⟨c,r⟩ := g.rows i q
      refine ⟨c,fun _ j h => r _ (mem_sdiff.mp h).1 ?_⟩
      simpa using (mem_sdiff.mp h).2
    exact ⟨0,by simp [q]⟩
  choose f hf using w
  refine ⟨m,?_,?_,f,ray B p,disjoint_sdiff_self_right,hf⟩
  · obtain ⟨x,u⟩ := List.exists_mem_of_ne_nil l (fun e => by simp [e] at a)
    exact ⟨_,List.mem_toFinset.mpr u⟩
  intro i b j q
  simpa using g.mates _ (List.mem_toFinset.mp b) j q

omit [DecidableEq V] in
theorem forced (g : Block h B G l ⟨p,i :: r⟩) (m : x ∈ l) :
    i ∈ G.space ∧ G.forces x i := g.tasks _ m _ List.mem_cons_self

end Block

/-- Merging receives just the two representatives. The returned extra
constraints ensure their profiles align away from the newly forced columns. -/
structure Bridge (B : Matrix V V K) (G : Gauge V) (l : List V)
    (p q : Option V) (P : Pin V) : Prop where
  allowed : G.allowed l P.role
  tasks : ∀ i ∈ l, G.tasks i P.need
  left : Projects G.space P.need (ray B p) (ray B P.role)
  right : Projects G.space P.need (ray B q) (ray B P.role)
  width : P.need.length ≤ G.cap

def bundle (P Q R : Pin V) : Pin V := ⟨R.role,R.need ++ (P.need ++ Q.need)⟩

omit [DecidableEq V] in
theorem Block.bundle {R : Pin V}
    (a : Block h B G l P) (b : Block h B G r Q) (u : G.coupled l r)
    (g : Bridge B G (l ++ r) P.role Q.role R) :
    Block h B G (l ++ r) (bundle P Q R) := by
  have w : ∀ x ∈ l ++ P.need, x ∈ (l ++ r) ++ (DNS.bundle P Q R).need := by
    simp only [DNS.bundle,List.mem_append]
    tauto
  have y : ∀ x ∈ r ++ Q.need, x ∈ (l ++ r) ++ (DNS.bundle P Q R).need := by
    simp only [DNS.bundle,List.mem_append]
    tauto
  have z : ∀ x ∈ R.need, x ∈ (l ++ r) ++ (DNS.bundle P Q R).need :=
    fun x e => by simp [DNS.bundle,e]
  refine ⟨a.together.join b.together u,g.allowed,?_,?_,?_,?_⟩
  · intro x d
    apply (g.tasks x d).append
    apply Gauge.tasks.append
    · intro i m
      rcases List.mem_append.mp d with e|e
      · exact a.tasks x e i m
      obtain ⟨j,q⟩ := List.exists_mem_of_ne_nil (l := l) (by
        intro z
        have h := a.width
        have t : 0 < P.need.length := List.length_pos_of_mem m
        rw [z,List.length_nil,mul_zero] at h;omega)
      exact (a.tasks j q).relay (u _ q _ e).2 i m
    intro i m
    rcases List.mem_append.mp d with e|e
    · obtain ⟨j,q⟩ := List.exists_mem_of_ne_nil (l := r) (by
        intro z
        have h := b.width
        have t : 0 < Q.need.length := List.length_pos_of_mem m
        rw [z,List.length_nil,mul_zero] at h;omega)
      exact (b.tasks j q).relay (u _ e _ q).1 i m
    exact b.tasks x e i m
  · intro x d j f
    rcases List.mem_append.mp d with e|e
    · exact w j (a.mates _ e _ f)
    exact y j (b.mates _ e _ f)
  · intro x d
    rcases List.mem_append.mp d with e|e
    · exact ((a.rows x e).weaken w).trans (g.left.weaken z)
    exact ((b.rows x e).weaken y).trans (g.right.weaken z)
  simp only [DNS.bundle,List.length_append,mul_add]
  have h := a.width
  have j := b.width
  have k := g.width
  omega

end FastLDMI.Arms.DNS
