import FastLDMI.Ports.Pack

/-!
# Star choices and supports of copied hubs
-/
open Matrix Finset Sum LDMI FastLDMI.Star
open scoped Matrix symmDiff
namespace FastLDMI.Polar
open Bundle
abbrev Heads {V I : Type} (g : V → I) := ∀ i, Part g i

namespace Port
variable {V I : Type} {g : V → I} {h : Heads g} {d J : Finset V}

def hub (h : Heads g) (j : V) := (h (g j)).val

@[simp] theorem group (h : Heads g) (j : V) : g (hub h j) = g j := (h _).property

theorem hub_at (h : Heads g) {i : I} (j : Part g i) : hub h j.val = (h i).val := by
  rw [hub,j.property]

@[simp] theorem fix (h : Heads g) (j : V) : hub h (hub h j) = hub h j :=
  hub_at h (h _)

theorem hub_eq (h : Heads g) {x y : V} : hub h x = hub h y ↔ g x = g y := by
  refine ⟨fun e => ?_,fun e => by rw [hub,hub,e]⟩
  rw [← group h x,e,group h y]

variable [Fintype V] [DecidableEq V] [DecidableEq I]

def Picks (h : Heads g) (J : Finset V) :=
  ∀ i, ∃ j, cut g i J = pattern j (h i)

theorem Distinct.picks (s : Distinct (hub h) d) : Picks h (spread (hub h) d) := by
  intro i
  obtain ⟨u,v⟩ := distinct_iff.mp s
  by_cases e : ∃ j : Part g i, j.val ∈ d
  · obtain ⟨j,m⟩ := e
    have a (x : Part g i) : x.val ∈ d ↔ x = j := by
      refine ⟨fun k => Subtype.ext (u k m ((hub_eq h).mpr (x.property.trans j.property.symm))),
        fun eq => eq.symm ▸ m⟩
    have b (x : Part g i) : (∃ k ∈ d, hub h k = x.val) ↔ x = h i := by
      constructor
      · rintro ⟨k,_,n⟩
        have n' : g k = i := by rw [← group h k,n,x.property]
        exact Subtype.ext (n.symm.trans (hub_at h (⟨k,n'⟩ : Part g i)))
      · rintro rfl; exact ⟨j.val,m,hub_at ..⟩
    have y : j ≠ h i := by
      intro k; apply v _ m
      rw [hub_at h j,← k]; exact m
    refine ⟨j,?_⟩
    ext x
    rw [mem_cut,spread_mem,a,b,pattern,mem_symmDiff,mem_singleton,mem_singleton]
    grind
  · refine ⟨h i,?_⟩
    ext j
    rw [mem_cut,spread_mem,pattern,mem_symmDiff]
    have z (k : V) (m : k ∈ d) : hub h k ≠ j.val := by
      intro f
      have k' : g k = i := by rw [← group h k,f,j.property]
      exact e ⟨⟨k,k'⟩,m⟩
    have n : j.val ∉ d := fun m => e ⟨j,m⟩
    simp [n]; exact z

omit [Fintype V] [DecidableEq I] in
theorem distinct_ne (s : Distinct (hub h) d) (i : V) (t : i ∈ d) : i ≠ hub h i :=
  fun y => (distinct_iff.mp s).2 i t (y ▸ t)

variable [Fintype I]

theorem Picks.spread (s : Picks h J) : ∃ d, Distinct (hub h) d ∧ Port.spread (hub h) d = J := by
  choose a p using s
  let t := univ.filter (fun i => a i ≠ h i)
  let d := t.image fun i => (a i).val
  have u : Set.InjOn (hub h) ↑d := by
    intro x mx y my z
    obtain ⟨i,_,rfl⟩ := mem_image.mp mx
    obtain ⟨j,_,rfl⟩ := mem_image.mp my
    have f := (hub_eq h).mp z
    rw [(a i).property,(a j).property] at f
    rw [f]
  have b : Distinct (hub h) d := by
    refine distinct_iff.mpr ⟨u,?_⟩
    intro x mx m
    obtain ⟨i,mi,rfl⟩ := mem_image.mp mx
    obtain ⟨j,_,k⟩ := mem_image.mp m
    have y := congrArg g k
    rw [(a j).property,group h,(a i).property] at y
    subst j; rw [hub_at] at k
    exact (mem_filter.mp mi).2 (Subtype.ext k)
  have e (i : I) (j : Part g i) :
      j.val ∈ d ↔ a i ≠ h i ∧ j = a i := by
    constructor
    · intro m
      obtain ⟨k,mk,n⟩ := mem_image.mp m
      have y := congrArg g n
      rw [(a k).property,j.property] at y
      subst k
      exact ⟨(mem_filter.mp mk).2,Subtype.ext n.symm⟩
    · rintro ⟨x,rfl⟩
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,x⟩,rfl⟩
  have f (i : I) (j : Part g i) :
      (∃ k ∈ d, hub h k = j.val) ↔ a i ≠ h i ∧ j = h i := by
    constructor
    · rintro ⟨k,m,n⟩
      have y : g k = i := by rw [← group h k,n,j.property]
      let z : Part g i := ⟨k,y⟩
      exact ⟨((e i z).mp m).1,Subtype.ext (n.symm.trans (hub_at h z))⟩
    · rintro ⟨y,rfl⟩
      exact ⟨_,(e _ _).mpr ⟨y,rfl⟩,hub_at ..⟩
  refine ⟨d,b,?_⟩
  suffices ∀ i (j : Part g i), j.val ∈ Port.spread (hub h) d ↔ j.val ∈ J from
    Finset.ext fun x => this (g x) ⟨x,rfl⟩
  intro i j
  rw [spread_mem,e,f,← mem_cut g (x := j),p,pattern,mem_symmDiff,mem_singleton,mem_singleton]
  grind

end Port
end FastLDMI.Polar
