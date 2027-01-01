import FastLDMI.Grove.Pending

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Grove
open Arbor Polar Motion Isle
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

open Hunt.Code
def isLeaf : Twig V K → Bool
  | .pair .. => true
  | _ => false

def leaves (C : Finset V) (x : Store V K) :=
  C.filter fun i => isLeaf (x.nodes (x.m i))

theorem leaf_ok (C : Finset V) (x : Store V K) (d : Decision V K) (m : V → V) :
    Rack.Frame C (leaves C x) (leafBasis C m x d) := by
  intro i j v
  simp only [leafBasis,cut,revise,of_apply] at v
  split at v
  · rename_i t
    refine ⟨t.1,t.2,.inl (mem_filter.mpr ⟨t.1,?_⟩)⟩
    cases w : x.nodes (x.m i) <;> rw [w] at v <;> first | rfl | contradiction
  · contradiction

theorem leaf_count (v : Scene P C x L) (h : V) :
    (leaves C x).card ≤ (light x.m C h).card + 2 := by
  by_cases g : ∃ i ∈ leaves C x, x.m i = h
  · obtain ⟨i,u,rfl⟩ := g
    have e := (mem_filter.mp u).2
    have y := v.forest.stored i trivial
    have t : ∀ j, x.m j = x.m i → j = x.m i ∨ j = (subproblem C P).mate (x.m i) := by
      cases w : x.nodes (x.m i) with
      | point | fork => rw [w] at e; contradiction
      | pair R J =>
        rw [w] at y
        cases y with
        | pair z => exact fun j m => (z.two j).mp ⟨trivial,m⟩
    have a : leaves C x ⊆ light x.m C (x.m i) ∪ {x.m i,(subproblem C P).mate (x.m i)} := by
      intro j b
      by_cases k : x.m j = x.m i
      · exact mem_union.mpr (.inr (by simpa only [mem_insert,mem_singleton] using t j k))
      exact mem_union.mpr (.inl (mem_filter.mpr ⟨(mem_filter.mp b).1,k⟩))
    exact (card_le_card a).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_le_two ..) _))
  have a : leaves C x ⊆ light x.m C h :=
    fun i t => mem_filter.mpr ⟨(mem_filter.mp t).1,fun y => g ⟨_,t,y⟩⟩
  exact (card_le_card a).trans (Nat.le_add_right _ _)

theorem leaf_size (v : Scene P C x L) (h : V) (d : Axis V) :
    C.card * (leaves C x).card ≤ pairs x.m C + 2*d.len := by
  have a := largest_ok d x.m (order_collect d C) h
  refine (Nat.mul_le_mul_left _ (leaf_count v (largest d x.m (Pulse.collect d C).val h).val)).trans ?_
  rw [Nat.mul_add,Nat.mul_comm _ 2,d.length_eq]
  exact Nat.add_le_add (light_pairs a) (Nat.mul_le_mul_left 2 (card_le_univ _))


end
end FastLDMI.Grove
