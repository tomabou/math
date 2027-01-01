import FastLDMI.Arms.DNS.Outside
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Distance labels for the low-degree test

Roots consist of all high-degree rows, or a single distinguished
axis if no such row exists. A step may use a nonzero entry or a mate
edge. A row beyond the reachable region has no finite stamp.
-/

def Near (h : V → V) (B : Matrix V V K) (i j : V) :=
  i ≠ j ∧ (h i = h j ∨ B i j ≠ 0)

omit [DecidableEq V] in
theorem Near.symm (a : Alt B) (v : Near h B i j) : Near h B j i :=
  ⟨Ne.symm v.1,v.2.imp Eq.symm (fun p => by rw [a.skew];exact neg_ne_zero.mpr p)⟩

omit [DecidableEq V] in
theorem Near.nonzero (a : Alt B) (p : B i j ≠ 0) : Near h B i j :=
  ⟨fun q => p (q ▸ a.diag _),Or.inr p⟩

structure Stamp (V : Type) where
  seen : Bool
  depth : ℕ
  parent : V

variable {l xs : List V} {mate : V → V} {adj : V → List V} {T : Seg V}
    {G : Gauge V}
variable {root : V → Bool} {F H : V → Stamp V} {v : V}


def AdjacentDepth (F : V → Stamp V) (i j : V) :=
  (F j).seen = true ∧ (F j).depth ≤ (F i).depth+1

structure Forest (h : V → V) (B : Matrix V V K) (s : Finset V) (root : V → Bool)
    (F : V → Stamp V) : Prop where
  starts : ∀ i ∈ s, root i = true → (F i).seen = true ∧ (F i).depth = 0
  parent : ∀ i ∈ s, (F i).seen = true → root i = false →
    (F i).parent ∈ s ∧ (F (F i).parent).seen = true ∧
    (F (F i).parent).depth+1 = (F i).depth ∧ Near h B i (F i).parent

structure Levels (h : V → V) (B : Matrix V V K) (s : Finset V) (root : V → Bool)
    (F : V → Stamp V) : Prop extends Forest h B s root F where
  follows : ∀ i ∈ s, (F i).seen = true → ∀ j ∈ s, Near h B i j → AdjacentDepth F i j

def darkPart (s : Finset V) (F : V → Stamp V) := s.filter (fun i => (F i).seen = false)

theorem Levels.island (g : Levels h B s root F) (a : Alt B) (w : Whole h s)
    (b : v ∈ s) (q : root v = true) (p : x ∈ s) (z : (F x).seen = false) :
    Side h B s (darkPart s F) := by
  have t := (g.starts v b q).1
  have no (i) (m : i ∈ darkPart s F) (j) (y : j ∈ s) (r : Near h B i j) :
      j ∈ darkPart s F := by
    refine mem_filter.mpr ⟨y,?_⟩
    cases u : (F j).seen with
    | false => rfl
    | true =>
      obtain ⟨k,l⟩ := mem_filter.mp m
      have e := (g.follows j y u i k (r.symm a)).1
      simp [e] at l
  refine ⟨⟨filter_subset _ _,fun u => ?_⟩,⟨x,mem_filter.mpr ⟨p,z⟩⟩,?_,0,0,
    disjoint_sdiff_self_right,?_⟩
  · have h := (mem_filter.mp (u b)).2;simp [t] at h
  · intro i l j e
    by_cases f : i = j
    · exact f ▸ l
    exact no i l j (w i (mem_filter.mp l).1 j e) ⟨f,Or.inl e.symm⟩
  intro i l j e
  rw [Pi.zero_apply,zero_mul]
  by_contra f
  exact (mem_sdiff.mp e).2 (no i l j (mem_sdiff.mp e).1 (Near.nonzero a f))

def LowSide (h : V → V) (B : Matrix V V K) (s : Finset V) (root : V → Bool)
    (F : V → Stamp V) (u : Finset V) :=
  Side h B s u ∧ (∀ i ∈ u, root i = false) ∧
    ∀ i ∈ u, Boundary B s u i → (F i).seen = true

theorem Levels.candidate (g : Levels h B s root F) (a : Alt B) (w : Whole h s)
    (b : v ∈ s) (q : root v = true) (m : Side h B s u) (p : ∀ i ∈ u, root i = false) :
    ∃ t, LowSide h B s root F t ∧ t.Nonempty := by
  by_cases y : ∀ i ∈ s, (F i).seen = true
  · exact ⟨u,⟨m,p,fun _ z _ => y _ (m.proper.1 z)⟩,m.nonempty⟩
  push Not at y
  obtain ⟨x,e,r⟩ := y
  have z : (F x).seen = false := by cases c : (F x).seen <;> simp_all
  have c := g.island a w b q e z
  refine ⟨_,⟨c,?_,?_⟩,c.nonempty⟩
  · intro i n
    obtain ⟨f,r⟩ := mem_filter.mp n
    cases t : root i with
    | false => rfl
    | true => have h := (g.starts i f t).1;simp [h] at r
  intro i n h
  obtain ⟨j,v,y⟩ := h
  obtain ⟨e,z⟩ := mem_sdiff.mp v
  have w : (F j).seen = true := by
    cases c : (F j).seen with
    | false => exact (z (mem_filter.mpr ⟨e,c⟩)).elim
    | true => rfl
  exact (g.follows j e w i (mem_filter.mp n).1 ((Near.nonzero a y).symm a)).1

end FastLDMI.Arms.DNS
