import NR53.GroveOrder

/-! Each class receives a lower and an upper accounting vertex. Only the column axes newly introduced on this chain need a second copy. Tokens make coincident physical supports strictly nested. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Finset Contacts Recovery
open scoped Classical
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
namespace Grove
variable {M : Finset I} {A B : K → Finset I} {b : K → Bool} {x y z : K} {i : I} 
  {u v w : K × Bool} {h : Grove M A B b}

section

abbrev Vertex (K : Type) := Option (K × Bool)
abbrev Pad (I K : Type) := (I × Bool × Bool) ⊕ Vertex K

def located (A B : K → Finset I) (u : K × Bool) :=
  if u.2 then B u.1 else A u.1

def contains (M : Finset I) (A B : K → Finset I) (b : K → Bool)
    (u : K × Bool) : Pad I K → Prop
  | .inl (i,false,false) => i ∈ B u.1
  | .inl (i,true,false) => i ∈ located A B u
  | .inl (_,_,true) => False
  | .inr none => False
  | .inr (some v) => below M B b v u

def zoneSet (M : Finset I) (A B : K → Finset I) (b : K → Bool) :
    Vertex K → Finset (Pad I K)
  | none => univ
  | some u => univ.filter (contains M A B b u)

@[simp] theorem belongs {j : Pad I K} : j ∈ zoneSet M A B b (some u) ↔ contains M A B b u j :=
  mem_filter.trans (and_iff_right (mem_univ _))

variable (h : Grove M A B b)
include h

theorem located_in : located A B u ⊆ B u.1 := by
  unfold located
  split
  · exact Subset.rfl
  exact h.sub _

theorem located_mono (e : below M B b u v) : located A B u ⊆ located A B v := by
  rcases h.split_order e with rfl|⟨a,k,t⟩|s
  · exact Subset.rfl
  · simp only [located,a,k,t,Bool.false_eq_true,ite_false,ite_true]
    exact h.sub _
  apply h.located_in.trans
  unfold located
  split
  · exact e.1
  exact h.before s

theorem inclusion : zoneSet M A B b (some u) ⊆ zoneSet M A B b (some v) ↔ below M B b u v := by
  constructor
  · intro e
    have m : Sum.inr (some u) ∈ zoneSet M A B b (some u) := belongs.mpr (below_refl _)
    exact belongs.mp (e m)
  intro e j f
  apply belongs.mpr
  replace f := belongs.mp f
  rcases j with ⟨i,d,t⟩|(_|r)
  · cases d <;> cases t
    · exact e.1 f
    · exact f
    · exact h.located_mono e f
    · exact f
  · exact f
  exact below_trans f e

theorem common {j : Pad I K} (l : j ∈ zoneSet M A B b (some u)) 
    (r : j ∈ zoneSet M A B b (some v)) : ∃ i, i ∈ B u.1 ∧ i ∈ B v.1 := by
  replace l := belongs.mp l
  replace r := belongs.mp r
  rcases j with ⟨i,d,t⟩|(_|w)
  · cases d <;> cases t
    · exact ⟨i,l,r⟩
    · exact False.elim l
    · exact ⟨i,h.located_in l,h.located_in r⟩
    exact False.elim l
  · exact False.elim l
  obtain ⟨i,p⟩ := h.pos w.1
  have q := (mem_inter.mp p).1
  exact ⟨i,(show below M B b w u from l).1 q,(show below M B b w v from r).1 q⟩

end

/-! The accounting supports form a tree with a formal extra root. Its separate copy of the marked axes gives the factor two needed at the root. -/
section

theorem live (t : Vertex K) : (zoneSet M A B b t).Nonempty := by
  cases t with
  | none => exact ⟨.inr none,mem_univ _⟩
  | some u => exact ⟨.inr (some u),belongs.mpr (below_refl _)⟩

theorem proper (u : K × Bool) :
    zoneSet M A B b (some u) ⊂ zoneSet M A B b none :=
  ⟨subset_univ _,fun e => False.elim (belongs.mp (e (show Sum.inr none ∈ zoneSet M A B b none
    from mem_univ _)))⟩

variable (h : Grove M A B b)
include h

theorem tree : Contacts.Tree (zoneSet M A B b) := by
  refine ⟨?_,?_,⟨none,rfl⟩⟩
  · rintro (_|u) (_|v) t
    · rfl
    · exact ((proper v).2 t.subset).elim
    · exact ((proper u).2 t.symm.subset).elim
    exact congrArg some (h.asymmetric (h.inclusion.mp t.subset) (h.inclusion.mp t.symm.subset))
  rintro (_|u) (_|v) j p q
  · exact .inl Subset.rfl
  · exact .inr (subset_univ _)
  · exact .inl (subset_univ _)
  obtain ⟨i,e,f⟩ := h.common p q
  exact (h.ordered e f).imp h.inclusion.mpr h.inclusion.mpr

theorem proper_of (l : prior M B b u.1 v.1) :
    zoneSet M A B b (some u) ⊂ zoneSet M A B b (some v) :=
  ⟨h.inclusion.mpr (below_of l),fun s => not_lt_of_ge (h.inclusion.mp s).2 (strict l)⟩

theorem separated (l : Disjoint (B u.1) (B v.1)) :
    Disjoint (zoneSet M A B b (some u)) (zoneSet M A B b (some v)) := by
  rw [disjoint_left]
  intro i p q
  obtain ⟨j,r,s⟩ := h.common p q
  exact disjoint_left.mp l r s

end

/-! Exact counts of marked axes in the two vertices for each class and in the root. -/
def marker (K : Type) (i : I × Bool) : Pad I K := .inl (i.1,false,i.2)
def marks (K : Type) [DecidableEq K] (M : Finset I) : Finset (Pad I K) :=
  (M ×ˢ (univ : Finset Bool)).image (marker K)

theorem mark_count : (marks K M).card = M.card*2 := by
  have e : Function.Injective (marker (I:=I) K) := by
    rintro ⟨x,b⟩ ⟨y,c⟩ t
    simpa [marker] using t
  rw [marks,card_image_of_injective _ e,card_product,card_univ,Fintype.card_bool]

theorem on_root :
    (rows (marks K M) (zoneSet M A B b) none).card = M.card*2 := by
  rw [rows,zoneSet,univ_inter,mark_count]

theorem mark_real (i : I) (e : i ∈ M) :
    Sum.inl (i,false,false) ∈ marks K M := 
  mem_image.mpr ⟨(i,false),mem_product.mpr ⟨e,mem_univ _⟩,rfl⟩

theorem on_layer (u : K × Bool) :
    (rows (marks K M) (zoneSet M A B b) (some u)).card = (B u.1 ∩ M).card := by
  let f (i : I) := (Sum.inl (i,false,false) : Pad I K)
  have e : Function.Injective f := fun x y h => (Prod.mk.inj (Sum.inl.inj h)).1
  suffices r : rows (marks K M) (zoneSet M A B b) (some u) = (B u.1 ∩ M).image f by
    rw [r,card_image_of_injective _ e]
  ext j
  constructor
  · rintro t
    obtain ⟨c,g⟩ := mem_inter.mp t
    obtain ⟨⟨i,a⟩,p,rfl⟩ := mem_image.mp g
    cases a
    · exact mem_image.mpr ⟨i,mem_inter.mpr ⟨belongs.mp c,(mem_product.mp p).1⟩,rfl⟩
    exact False.elim (belongs.mp c)
  intro t
  obtain ⟨i,p,rfl⟩ := mem_image.mp t
  exact mem_inter.mpr ⟨belongs.mpr (mem_inter.mp p).1,mark_real _ (mem_inter.mp p).2⟩

end Grove

end NR53.Packing
