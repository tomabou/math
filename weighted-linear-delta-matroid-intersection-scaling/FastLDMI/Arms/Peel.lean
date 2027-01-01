import FastLDMI.Arms.Wire

/-! # Removing all the forced unit links

At each stage there is one forced mate for every remaining positive
level. The reduced minor retains the initial hub and the last endpoint
in each nonempty group.
-/
open Finset Sum LDMI
namespace FastLDMI.Arms.Track

def cross {T L : Type} (t : Finset T) (u v : Finset L) := t.disjSum (u.disjSum v)

variable {T G L K : Type}

@[simp] theorem in_cross {t : Finset T} {u v : Finset L} {x : T} :
    inl x ∈ cross t u v ↔ x ∈ t := by simp [cross]

@[simp] theorem hub_cross {t : Finset T} {u v : Finset L} {x : L} :
    hub x ∈ cross t u v ↔ x ∈ u := by simp [cross,hub]

@[simp] theorem end_cross {t : Finset T} {u v : Finset L} {x : L} :
    endpt x ∈ cross t u v ↔ x ∈ v := by simp [cross,endpt]

variable [DecidableEq G] [DecidableEq L] (a : Track G L)
    (t : Finset T) (d s : Finset L)

def partialSet := cross t (a.first d ∪ s) (a.top d ∪ a.covered d s)

theorem partial_nil : a.partialSet t d ∅ = cross t (a.first d) (a.top d) := by
  simp [partialSet,covered]

variable {a t d s} {x y : L} {B : Mat (Axes T L) K}

theorem partial_end (h : endpt x ∈ a.partialSet t d s) : x ∈ d := by
  rcases mem_union.mp (end_cross.mp h) with m|m
  · exact (mem_top.mp m).1
  exact (mem_covered.mp m).1

theorem partial_high (h : x ∈ s) : hub x ∈ a.partialSet t d s :=
  hub_cross.mpr (mem_union_right _ h)

theorem partial_low (h : x ∈ s) (k : y ∈ d) (f : a.follows x y) :
    endpt y ∈ a.partialSet t d s :=
  end_cross.mpr (mem_union_right _ (mem_covered.mpr ⟨k,x,h,f⟩))

namespace Prefix
variable (p : a.Prefix d)
include p

theorem partial_all (t : Finset T) : a.partialSet t d (a.rest d) = axes t d := by
  have h : a.first d ∪ a.rest d = d := by
    ext i
    simp only [mem_union,mem_first,mem_rest]
    grind
  have e : a.top d ∪ a.covered d (a.rest d) = d := by
    ext i
    constructor
    · intro g
      rcases mem_union.mp g with w|w
      · exact (mem_top.mp w).1
      exact (mem_covered.mp w).1
    intro hit
    by_cases k : i ∈ a.top d
    · exact mem_union_left _ k
    exact mem_union_right _ (mem_covered.mpr ⟨hit,p.not_top hit k⟩)
  rw [partialSet,h,e]
  rfl

theorem remove_link [DecidableEq T] (t : Finset T) (sub : s ⊆ a.rest d) (hx : x ∉ s)
    (m : x ∈ a.rest d) (hy : y ∈ d) (f : a.follows x y) :
    a.partialSet t d (insert x s) \ {hub x,endpt y} = a.partialSet t d s := by
  have not_first : x ∉ a.first d := fun g =>
    (mem_rest.mp m).2.ne' (mem_first.mp g).2
  have not_top : y ∉ a.top d := fun g => top_no g (mem_rest.mp m).1 f
  have not_cov : y ∉ a.covered d s := by
    intro hit
    obtain ⟨_,i,n,b⟩ := mem_covered.mp hit
    exact hx ((p.next_unique (mem_rest.mp (sub n)).1 (mem_rest.mp m).1 b f) ▸ n)
  have g : a.covered d (insert x s) = insert y (a.covered d s) := by
    ext i
    constructor
    · intro e
      obtain ⟨n,j,q,b⟩ := mem_covered.mp e
      rcases mem_insert.mp q with rfl|w
      · exact mem_insert.mpr (.inl (p.prev_unique n hy b f))
      exact mem_insert_of_mem (mem_covered.mpr ⟨n,j,w,b⟩)
    intro e
    rcases mem_insert.mp e with rfl|w
    · exact mem_covered.mpr ⟨hy,_,mem_insert_self ..,f⟩
    obtain ⟨n,j,q,b⟩ := mem_covered.mp w
    exact mem_covered.mpr ⟨n,_,mem_insert_of_mem q,b⟩
  ext i
  rcases i with i|(i|i)
  · simp [partialSet,cross,hub,endpt]
  · by_cases b : i = x
    · subst i
      simp [partialSet,cross,hub,endpt,not_first,hx]
    simp [partialSet,cross,hub,endpt,b]
  by_cases b : i = y
  · subst i
    simp [partialSet,cross,hub,endpt,g,not_top,not_cov]
  simp [partialSet,cross,hub,endpt,g,b]

variable [DecidableEq T] [Fintype T] [Fintype L] [Field K]

theorem peel (alt : Alt B) (sub : s ⊆ a.rest d) :
    Reg (a.wire B) (a.partialSet t d s) ↔
    Reg (a.wire B) (cross t (a.first d) (a.top d)) := by
  induction s using Finset.induction_on with
  | empty => rw [partial_nil]
  | @insert x s hx ih =>
    obtain ⟨m,w⟩ := insert_subset_iff.mp sub
    obtain ⟨m₁,m₂⟩ := mem_rest.mp m
    obtain ⟨y,hy,f⟩ := p.prev x m₁ m₂
    have only : ∀ v ∈ a.partialSet t d (insert x s), Edge (a.wire B) (hub x) v → v = endpt y := by
      intro v n e
      obtain ⟨j,rfl,q⟩ := edge_only m₂ e
      rw [p.prev_unique (partial_end n) hy q f]
    rw [reg_leaf (a.wire_alt alt) (partial_high (mem_insert_self ..))
      (partial_low (mem_insert_self ..) hy f) (edge f) only,
      p.remove_link t w hx m hy f]
    exact ih w

theorem peel_all (alt : Alt B) :
    Reg (a.wire B) (axes t d) ↔ Reg (a.wire B) (cross t (a.first d) (a.top d)) := by
  rw [← p.partial_all t]
  exact p.peel alt Subset.rfl

end Prefix
end FastLDMI.Arms.Track
