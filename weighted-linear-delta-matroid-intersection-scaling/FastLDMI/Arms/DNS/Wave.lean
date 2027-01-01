import FastLDMI.Arms.DNS.Frontier
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Breadth-first frontier invariant -/

variable {l xs : List V} {mate : V → V} {adj : V → List V} {T : Seg V}
    {G : Gauge V}
variable {root : V → Bool} {F H : V → Stamp V} {v : V}
variable {N : V → List V}
variable {c d r : List (V × V)}


structure AtDepth (h : V → V) (B : Matrix V V K) (s : Finset V)
    (F : V → Stamp V) (n : ℕ) (i j : V) : Prop where
  left : i ∈ s
  seen : (F i).seen = true
  depth : (F i).depth+1 = n
  right : j ∈ s
  near : Near h B i j

def Batch (h : V → V) (B : Matrix V V K) (s : Finset V)
    (F : V → Stamp V) (n : ℕ) (c : List (V × V)) :=
  ∀ i j, (i,j) ∈ c → AtDepth h B s F n i j

structure Wave (h : V → V) (B : Matrix V V K) (s : Finset V) (root : V → Bool)
    (F : V → Stamp V) (n : ℕ) (c d : List (V × V)) : Prop where
  forest : Forest h B s root F
  bound : ∀ i ∈ s, (F i).seen = true → (F i).depth ≤ n
  current : Batch h B s F n c
  later : Batch h B s F (n+1) d
  covers : ∀ i ∈ s, (F i).seen = true → ∀ j ∈ s, Near h B i j →
    AdjacentDepth F i j ∨ (i,j) ∈ c ∨ (i,j) ∈ d

omit [DecidableEq V] in
theorem Wave.finish (g : Wave h B s root F n [] []) : Levels h B s root F := by
  refine ⟨g.forest,?_⟩
  intro i p q j w e
  simpa using g.covers i p q j w e

omit [DecidableEq V] in
theorem Wave.advance (g : Wave h B s root F n [] d) :
    Wave h B s root F (n+1) d [] := by
  refine ⟨g.forest,fun i p q => Nat.le_succ_of_le (g.bound i p q),
    g.later,fun _ _ y => by contradiction,?_⟩
  intro i p q j w e
  simpa using g.covers i p q j w e

omit [DecidableEq V] in
theorem Batch.tail (g : Batch h B s F n ((x,y) :: c)) : Batch h B s F n c :=
  fun _ _ v => g _ _ (List.mem_cons_of_mem _ v)

omit [DecidableEq V] in
theorem Wave.past (g : Wave h B s root F n ((x,y) :: c) d) (e : (F y).seen = true) :
    Wave h B s root F n c d := by
  have a := g.current x y List.mem_cons_self
  refine ⟨g.forest,g.bound,g.current.tail,g.later,?_⟩
  intro i p q j w f
  rcases g.covers i p q j w f with z|z|z
  · exact Or.inl z
  · rcases List.mem_cons.mp z with m|m
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj m
      exact Or.inl ⟨e,(g.bound _ w e).trans a.depth.ge⟩
    exact Or.inr (Or.inl m)
  exact Or.inr (Or.inr z)

def initStamp (root : V → Bool) (l : List V) :=
  scatter (fun i => (⟨false,0,i⟩ : Stamp V)) (fun i =>
    ⟨⟨root i,0,i⟩,steps [.read,.read,.read,.write,.write,.write]⟩) l

theorem initStamp_time (root : V → Bool) (l : List V) :
    (initStamp root l).time ≤ 3+16*l.length :=
  scatter_time _ _ _ (n := 6) (by intros;exact le_rfl)

theorem initStamp_at (root : V → Bool) (p : i ∈ l) :
    (initStamp root l).result i = ⟨root i,0,i⟩ := scatter_at _ _ p

theorem Sparse.begin (g : Sparse h B s root N a) (q : l.toFinset = s) :
    Wave h B s root (initStamp root l).result 1 (DNS.openEdges root N l).result [] := by
  have w (i) : i ∈ l ↔ i ∈ s := by rw [← List.mem_toFinset,q]
  have z (i) (p : i ∈ s) := initStamp_at root ((w i).mpr p)
  refine ⟨⟨?_,?_⟩,?_,?_,(fun _ _ y => by contradiction),?_⟩
  · intro i p e
    simp [z _ p,e]
  · intro i p e f
    simp [z _ p,f] at e
  · intro i p _
    simp [z _ p]
  · intro x y m
    obtain ⟨p,r,u,t⟩ := (openEdges_mem root N l x y).mp m
    have n := (w _).mp p
    obtain ⟨j,v⟩ := (g.near y n r x).mp u
    exact ⟨j,by simp [z _ j,t],by simp [z _ j],n,v.symm g.alt⟩
  intro i p e j u f
  rw [z _ p] at e
  cases r : root j with
  | true => exact Or.inl ⟨by simp [z _ u,r],by simp [z _ p,z _ u]⟩
  | false =>
    exact Or.inr (Or.inl ((openEdges_mem _ _ _ _ _).mpr
      ⟨(w j).mpr u,r,(g.near _ u r _).mpr ⟨p,f.symm g.alt⟩,e⟩))

end FastLDMI.Arms.DNS
