import GMP.Greedy.Forest

/-!
# Relating representatives to graphic independence

An invariant stores no paths. It records two facts about the mathematical
partition: all selected edges have equal-colored endpoints, and each vertex
can be joined to its color in the span of the selected incidence columns.
Summing over one component separates every edge whose colors differ.
-/

namespace GMP.Greedy

open Finset Submodule

variable {n m : ℕ} {c : Color n} {a b x y : Fin n}

abbrev Vector (n : ℕ) := Fin n → ZMod 2

def point (x : Fin n) : Vector n := fun v => if x = v then 1 else 0

def diff (x y : Fin n) : Vector n := point x - point y

theorem diff_add (x y z : Fin n) : diff x y + diff y z = diff x z :=
  sub_add_sub_cancel _ _ _

theorem diff_reverse (x y : Fin n) : -diff x y = diff y x := neg_sub _ _

def cut (c : Color n) (a : Fin n) : Vector n →ₗ[ZMod 2] ZMod 2 :=
  ∑ i ∈ component c a, LinearMap.proj i

theorem cut_point (c : Color n) (a x : Fin n) :
    cut c a (point x) = if c x = a then 1 else 0 := by
  simp [cut,LinearMap.sum_apply,point]

theorem cut_diff (c : Color n) (a x y : Fin n) :
    cut c a (diff x y) = (if c x = a then 1 else 0) - (if c y = a then 1 else 0) := by
  rw [diff,map_sub,cut_point,cut_point]

variable {G : Instance (Fin n) (Fin m)} {S : Finset (Fin m × Bool)} {e : Fin m × Bool}

theorem incidence_diff (G : Instance (Fin n) (Fin m)) (e : Fin m × Bool) :
    G.incidence e = diff (G.edge e).1 (G.edge e).2 := by
  funext v
  by_cases l : (G.edge e).1 = v <;> by_cases r : (G.edge e).2 = v <;>
    simp [Instance.incidence,Instance.endsAt,diff,point,l,r]
  decide

def space (G : Instance (Fin n) (Fin m)) (S : Finset (Fin m × Bool)) :=
  span (ZMod 2) (G.incidence '' (S : Set (Fin m × Bool)))

structure Components (G : Instance (Fin n) (Fin m)) (S : Finset (Fin m × Bool))
    (c : Color n) : Prop where
  closed : ∀ e ∈ S, c (G.edge e).1 = c (G.edge e).2
  path : ∀ x, diff x (c x) ∈ space G S

theorem Components.empty (G : Instance (Fin n) (Fin m)) :
    Components G ∅ id := ⟨by simp,fun x => by simp [diff]⟩

theorem Components.cut_zero (h : Components G S c) (a : Fin n) :
    space G S ≤ LinearMap.ker (cut c a) := by
  apply span_le.mpr
  rintro _ ⟨e,he,rfl⟩
  apply LinearMap.mem_ker.mpr
  rw [incidence_diff,cut_diff,h.closed _ he,sub_self]

theorem Components.span_iff (h : Components G S c) :
    diff x y ∈ space G S ↔ c x = c y := by
  constructor
  · intro mem
    have zero := LinearMap.mem_ker.mp (h.cut_zero (c x) mem)
    rw [cut_diff,ite_eq_left rfl] at zero
    by_contra ne
    rw [ite_eq_right (Ne.symm ne),sub_zero] at zero
    exact one_ne_zero zero
  · intro eq
    have p := h.path x
    rw [eq] at p
    have q := (space G S).neg_mem (h.path y)
    rw [diff_reverse] at q
    rw [← diff_add x (c y) y]
    exact (space G S).add_mem p q

theorem Components.insert_iff (h : Components G S c) (fresh : e ∉ S) :
    G.Forest (insert e S) ↔ G.Forest S ∧ c (G.edge e).1 ≠ c (G.edge e).2 := by
  rw [G.forest_iff_independent,G.forest_iff_independent,Finset.coe_insert,
    linearIndepOn_insert (show e ∉ (S : Set (Fin m × Bool)) from fresh),incidence_diff]
  exact and_congr_right fun _ => not_congr h.span_iff

/-- Either orientation is admissible, including a repeated endpoint. -/
def Direction (a b x y : Fin n) := (x = a ∧ y = b) ∨ (x = b ∧ y = a)

theorem Direction.merged (h : Direction a b x y) : redirect a b x = redirect a b y := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [redirect]

theorem Direction.distinct (h : Direction a b x y) : a ≠ b ↔ x ≠ y := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact ne_comm

theorem space_insert (G : Instance (Fin n) (Fin m)) (S : Finset (Fin m × Bool))
    (e : Fin m × Bool) : space G S ≤ space G (insert e S) := by
  apply span_le.mpr
  rintro _ ⟨f,hf,rfl⟩
  exact subset_span ⟨f,mem_insert_of_mem hf,rfl⟩

theorem Components.span_link (h : Components G S c) (e : Fin m × Bool) :
    diff (c (G.edge e).1) (c (G.edge e).2) ∈ space G (insert e S) := by
  have extend : space G S ≤ space G (insert e S) :=
    space_insert _ _ _
  have p := (space G (insert e S)).neg_mem (extend (h.path (G.edge e).1))
  rw [diff_reverse] at p
  have link : G.incidence e ∈ space G (insert e S) :=
    subset_span ⟨e,mem_insert_self _ _,rfl⟩
  rw [incidence_diff] at link
  have first := (space G (insert e S)).add_mem p link
  rw [diff_add] at first
  have last := (space G (insert e S)).add_mem first (extend (h.path (G.edge e).2))
  rwa [diff_add] at last

theorem Components.after (h : Components G S c)
    (dir : Direction a b (c (G.edge e).1) (c (G.edge e).2)) :
    Components G (insert e S) (merge c a b) := by
  have edge : diff a b ∈ space G (insert e S) := by
    have link := h.span_link e
    rcases dir with ⟨l,r⟩|⟨l,r⟩
    · rwa [l,r] at link
    rw [l,r] at link
    rw [← diff_reverse b a]
    exact (space G (insert e S)).neg_mem link
  refine ⟨?_,?_⟩
  · intro f hf
    rcases mem_insert.mp hf with rfl|old
    · exact dir.merged
    exact congrArg (redirect a b) (h.closed _ old)
  · intro v
    have extend : space G S ≤ space G (insert e S) :=
      space_insert _ _ _
    have p := extend (h.path v)
    unfold merge redirect
    by_cases eq : c v = a
    · rw [ite_eq_left eq,← diff_add v a b]
      rw [eq] at p
      exact (space G (insert e S)).add_mem p edge
    rw [ite_eq_right eq]
    exact p

end GMP.Greedy
