import NR53.Canonical

/-! Reconstructing a rooted tree after normalization. Each surviving
cut names one proper region. The root denotes the whole ground set. -/
set_option autoImplicit false
namespace NR53
open Finset

section
variable {r e v : ℕ} {D : Prices r e} {S : Selection r}

structure Regions (D : Prices r e) (v : ℕ) where
  root : Fin v
  area : Fin v → Selection r
  child : Fin e → Fin v
  top : area root = univ
  below : ∀ i ∈ D.live, area (child i) = D.side i
  child_ne : ∀ i ∈ D.live, child i ≠ root
  source : ∀ k, k ≠ root → ∃ i ∈ D.live, child i = k
  inj : Function.Injective area
  names : Set.InjOn child (↑D.live)
  nonempty : ∀ k, (area k).Nonempty
  nested : ∀ k l, area k ⊆ area l ∨ area l ⊆ area k ∨ Disjoint (area k) (area l)

namespace Regions

theorem build (nest : D.Nested) (odd : D.oddSides S) (simple : D.Simple S)
    (ev : S.card % 2 = 0) (pos : 0 < S.card) :
    Nonempty (Regions D (D.live.card+1)) := by
  let φ : Option ↥D.live ≃ Fin (D.live.card+1) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_option,Fintype.card_coe,Fintype.card_fin])
  let R : Option ↥D.live → Selection r := fun k =>
    match k with
    | none => univ
    | some i => D.side i.val
  let i := fun x : Fin e => if h : x ∈ D.live then φ (some ⟨x,h⟩) else φ none
  have ci (x : Fin e) (h : x ∈ D.live) : i x = φ (some ⟨x,h⟩) :=
    dite_eq_left h
  have ri : Function.Injective R := by
    rintro (_|j) (_|k) u
    · rfl
    · exact (Prices.region_proper odd ev k.property u.symm).elim
    · exact (Prices.region_proper odd ev j.property u).elim
    · exact congrArg some (Subtype.ext (simple.distinct j.property k.property u))
  refine ⟨⟨φ none,R ∘ φ.symm,i,by simp [R],?_,?_,?_,ri.comp φ.symm.injective,?_,?_,?_⟩⟩
  · intro x hx
    simp [ci x hx,R]
  · intro x hx
    simp [ci x hx]
  · intro k hk
    obtain ⟨j,rfl⟩ := φ.surjective k
    cases j with
    | none => exact (hk rfl).elim
    | some j => exact ⟨j.val,j.property,ci j.val j.property⟩
  · intro a ha b hb e
    rw [ci a ha,ci b hb] at e
    exact congrArg Subtype.val (Option.some.inj (φ.injective e))
  · intro k
    change (R (φ.symm k)).Nonempty
    cases φ.symm k with
    | none => exact (card_pos.mp pos).mono (subset_univ _)
    | some j => exact Prices.region_nonempty odd j.property
  · intro k l
    simp only [Function.comp_apply]
    cases φ.symm k <;> cases φ.symm l
    · exact Or.inl subset_rfl
    · exact Or.inr (Or.inl (subset_univ _))
    · exact Or.inl (subset_univ _)
    · exact nest _ _

variable (H : Regions D v)

theorem comparable {k l : Fin v} {x : Fin r} (hk : x ∈ H.area k) (hl : x ∈ H.area l) :
    H.area k ⊆ H.area l ∨ H.area l ⊆ H.area k := by
  rcases H.nested k l with a|a|a
  · exact Or.inl a
  · exact Or.inr a
  · exact (disjoint_left.mp a hk hl).elim

theorem meet {k l : Fin v} {x : Fin r} (hk : x ∈ H.area k) (hl : x ∈ H.area l)
    (size : (H.area k).card ≤ (H.area l).card) : H.area k ⊆ H.area l := by
  rcases H.comparable hk hl with h|h
  · exact h
  · exact (eq_of_subset_of_card_le h size).symm.subset

theorem minimal (x : Fin r) : ∃ k, x ∈ H.area k ∧ ∀ l, x ∈ H.area l → H.area k ⊆ H.area l := by
  let s := univ.filter (fun k => x ∈ H.area k)
  have ne : s.Nonempty := ⟨H.root,by simp [s,H.top]⟩
  obtain ⟨k,hk,u⟩ := exists_min_image s (fun i => (H.area i).card) ne
  have t := (mem_filter.mp hk).2
  exact ⟨k,t,fun l hl => H.meet t hl (u l (mem_filter.mpr ⟨mem_univ _,hl⟩))⟩

theorem parent (k : Fin v) (ne : k ≠ H.root) :
    ∃ l, H.area k ⊂ H.area l ∧ ∀ j, H.area k ⊂ H.area j → H.area l ⊆ H.area j := by
  let s := univ.filter (fun l => H.area k ⊂ H.area l)
  have z : H.area k ⊂ H.area H.root :=
    Finset.ssubset_iff_subset_ne.mpr ⟨by rw [H.top]; exact subset_univ _,fun h => ne (H.inj h)⟩
  have a : s.Nonempty := ⟨H.root,mem_filter.mpr ⟨mem_univ _,z⟩⟩
  obtain ⟨l,hl,g⟩ := exists_min_image s (fun i => (H.area i).card) a
  have h := (mem_filter.mp hl).2
  obtain ⟨x,hx⟩ := H.nonempty k
  exact ⟨l,h,fun j hj => H.meet (h.1 hx) (hj.1 hx) (g _ (mem_filter.mpr ⟨mem_univ _,hj⟩))⟩

end Regions

end

/-! Endpoint and child incidence in the tree of laminar regions. -/
section
variable {r e v : ℕ} {D : Prices r e}

structure Hierarchy (D : Prices r e) (v : ℕ) extends Regions D v where
  owner : Fin r → Fin v
  up : Fin v → Fin v
  home : ∀ x, x ∈ area (owner x)
  least : ∀ x k, x ∈ area k → area (owner x) ⊆ area k
  strict : ∀ k, k ≠ root → area k ⊂ area (up k)
  near : ∀ k, k ≠ root → ∀ l, area k ⊂ area l → area (up k) ⊆ area l

namespace Hierarchy
theorem of_regions (H : Regions D v) : Nonempty (Hierarchy D v) := by
  choose owner mem lo using H.minimal
  have existsUp (k : Fin v) : ∃ j, k ≠ H.root →
      H.area k ⊂ H.area j ∧ ∀ l, H.area k ⊂ H.area l → H.area j ⊆ H.area l := by
    by_cases h : k = H.root
    · exact ⟨k,fun z => (z h).elim⟩
    obtain ⟨j,e⟩ := H.parent k h
    exact ⟨j,fun _ => e⟩
  choose up rel using existsUp
  exact ⟨⟨H,owner,up,mem,lo,(fun k h => (rel k h).1),fun k h => (rel k h).2⟩⟩

variable (H : Hierarchy D v)
def kids (k : Fin v) := D.live.filter (fun i => H.up (H.child i) = k)
def base (k : Fin v) := D.live.filter (fun i => H.child i = k)
def star (k : Fin v) := H.base k ∪ H.kids k
def supers (k : Fin v) := univ.filter (fun l => H.area k ⊂ H.area l)
def shade (k : Fin v) := decide ((H.supers k).card % 2 = 1)
def loc : Locations r e v := ⟨H.owner,H.star,H.shade⟩

theorem up_ne {k : Fin v} (a : k ≠ H.root) : k ≠ H.up k :=
  fun eq => (Finset.ssubset_iff_subset_ne.mp (H.strict k a)).2 (congrArg H.area eq)

theorem father_unique {k l : Fin v} (kl : H.area k ⊂ H.area l)
    (lr : l ≠ H.root) (eq : H.up k = H.up l) : False := by
  have kr : k ≠ H.root := by
    rintro rfl; rw [H.top] at kl; exact kl.2 (subset_univ _)
  have t := H.near k kr l kl
  rw [eq] at t
  exact (H.strict l lr).2 t

theorem kid_sub {k : Fin v} {i : Fin e} (h : i ∈ H.kids k) :
    D.side i ⊂ H.area k := by
  obtain ⟨hi,hu⟩ := mem_filter.mp h
  rw [← hu,← H.below i hi]
  exact H.strict _ (H.child_ne _ hi)

theorem unique_kid {k : Fin v} {i j : Fin e} {x : Fin r}
    (hi : i ∈ H.kids k) (hj : j ∈ H.kids k)
    (xi : x ∈ D.side i) (xj : x ∈ D.side j) : i = j := by
  obtain ⟨ia,ib⟩ := mem_filter.mp hi
  obtain ⟨ja,jb⟩ := mem_filter.mp hj
  rw [← H.below i ia] at xi
  rw [← H.below j ja] at xj
  apply H.names ia ja
  apply H.inj
  by_contra ne
  rcases H.comparable xi xj with e|e
  · exact H.father_unique (Finset.ssubset_iff_subset_ne.mpr ⟨e,ne⟩)
      (H.child_ne j ja) (ib.trans jb.symm)
  · exact H.father_unique (Finset.ssubset_iff_subset_ne.mpr ⟨e,Ne.symm ne⟩)
      (H.child_ne i ia) (jb.trans ib.symm)

theorem under_kid {k : Fin v} {i : Fin e} {x : Fin r}
    (hi : i ∈ H.kids k) (xi : x ∈ D.side i) : H.owner x ≠ k := by
  have s := H.kid_sub hi
  obtain ⟨ia,_⟩ := mem_filter.mp hi
  rw [← H.below _ ia] at xi s
  intro e
  exact s.2 (e ▸ H.least _ _ xi)

theorem has_kid {x : Fin r} {k : Fin v} (hx : x ∈ H.area k) (ne : H.owner x ≠ k) :
    ∃ i ∈ H.kids k, x ∈ D.side i := by
  let s := univ.filter (fun l => x ∈ H.area l ∧ H.area l ⊂ H.area k)
  have a : s.Nonempty := ⟨H.owner x,mem_filter.mpr
    ⟨mem_univ _,H.home _,Finset.ssubset_iff_subset_ne.mpr ⟨H.least _ _ hx,fun e => ne (H.inj e)⟩⟩⟩
  obtain ⟨l,hl,large⟩ := exists_max_image s (fun j => (H.area j).card) a
  obtain ⟨xl,lk⟩ := (mem_filter.mp hl).2
  have nr : l ≠ H.root := by
    rintro rfl; rw [H.top] at lk; exact lk.2 (subset_univ _)
  have eq : H.up l = k := by
    apply H.inj
    by_contra hne
    have b := H.strict l nr
    have c : H.up l ∈ s := mem_filter.mpr ⟨mem_univ _,b.1 xl,
      Finset.ssubset_iff_subset_ne.mpr ⟨H.near l nr _ lk,hne⟩⟩
    exact (card_lt_card b).not_ge (large _ c)
  obtain ⟨i,hi,c⟩ := H.source _ nr
  exact ⟨i,mem_filter.mpr ⟨hi,by rw [c,eq]⟩,by rwa [← H.below _ hi,c]⟩

end Hierarchy

end

end NR53
