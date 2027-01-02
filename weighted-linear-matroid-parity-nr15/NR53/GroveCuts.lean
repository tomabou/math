import NR53.GroveTree
import NR53.GroveOrder

/-! Proof of the cut condition for every descendant, including both artificial vertices for the same row set. -/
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

def chosen (M : Finset I) (A B : K → Finset I) (b : K → Bool)
    (t : K → Option K) : Vertex K → Finset (Pad I K)
  | none => ∅
  | some (x,true) => zoneSet M A B b (some (x,false))
  | some (x,false) =>
    match t x with
    | none => ∅
    | some y => zoneSet M A B b (some (y,true))

theorem first_le (x : K) (u : Bool) : below M B b (x,false) (x,u) := by
  exact ⟨Subset.rfl,by cases u <;> simp [rank]⟩

theorem last_ge (x : K) (u : Bool) : below M B b (x,u) (x,true) :=
  ⟨Subset.rfl,by cases u <;> simp [rank]⟩

variable (h : Grove M A B b) {t : K → Option K} (p : ∀ x, Picks M B b x (t x))
include h p

theorem inner (u : Vertex K) : chosen M A B b t u ⊆ zoneSet M A B b u := by
  rcases u with _|⟨x,_|_⟩
  · exact empty_subset _
  · have l := p x
    rw [chosen]
    cases a : t x with
    | none => exact empty_subset _
    | some y =>
      rw [a] at l
      exact (h.proper_of l.1).1
  exact h.inclusion.mpr (first_le _ _)

theorem cuts : Cuts (zoneSet M A B b) (chosen M A B b t) (marks K M) := by
  refine ⟨h.tree,h.inner p,?_⟩
  rintro (_|⟨x,o⟩) (_|⟨y,u⟩) a
  · exact (a.2 Subset.rfl).elim
  · right
    rw [chosen,on_layer,on_root]
    exact ⟨disjoint_empty_right _,Nat.mul_le_mul_right 2 (card_le_card inter_subset_right)⟩
  · exact (a.2 (subset_univ _)).elim
  rcases h.split_order (h.inclusion.mp a.1) with e|⟨e,l,r⟩|q
  · exact (a.2 (congrArg (fun w => zoneSet M A B b (some w)) e).symm.subset).elim
  · change y = x at e
    change u = false at l
    change o = true at r
    subst y u o
    exact .inl Subset.rfl
  cases o
  · have l := p x
    rw [chosen,on_layer,on_layer]
    cases e : t x with
    | none =>
      rw [e] at l
      exact .inr ⟨disjoint_empty_right _,l y q⟩
    | some z =>
      rw [e] at l
      rcases l.2 y q with eq|f|⟨g,k⟩
      · subst z
        exact .inl (h.inclusion.mpr (last_ge _ _))
      · exact .inl (h.proper_of f).1
      exact .inr ⟨h.separated g,k⟩
  exact .inl (h.proper_of (v:=(x,false)) q).1

end Grove
end NR53.Packing
