import NR15.Root.Canonical
import NR15.Tier.Threshold

/-! Multilinear replacement of child labels by threshold bases. The
ordering of a product is left unchanged throughout the replacement. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Tree
open NR53 NR53.Wedge NR53.Wedge.Recover NR15.Root.Tags
open Finset Submodule
variable {F I L H C : Type} [Field F] [DecidableEq L]
  {Q : H → Tagged F I L} {T S : Set H} {J : Finset L} {k : H}
  {o : C → H} {v : C → Channel F I} {r : C → ℤ}
  {w b : ℤ} {x y : Channel F I}

def component (o : C → H) (v : C → Channel F I) (r : C → ℤ) (k : H) (d : ℤ) :=
  {z | (d ≤ 0 ∧ z = 1) ∨ ∃ i, o i = k ∧ d ≤ r i ∧ z = v i}

def Covers (Q : H → Tagged F I L) (T : Set H) (o : C → H)
    (v : C → Channel F I) (r : C → ℤ) : Prop :=
  ∀ k ∈ T, ∀ J y, Value Q k J y → y ∈ span F (component o v r k J.card)

def runs (o : C → H) (v : C → Channel F I) (r : C → ℤ)
    (S : Set H) (d : ℤ) : Set (Channel F I) :=
  {z | ∃ l : List C, (l.map o).Nodup ∧ (∀ i ∈ l, o i ∈ S) ∧
    d ≤ (l.map r).sum ∧ z = (l.map v).prod}

theorem runs_multiply (m : k ∈ S) {d u t : ℤ} (le : d ≤ u+t)
    (a : x ∈ component o v r k u) (b : y ∈ runs o v r (S \ {k}) t) :
    x*y ∈ runs o v r S d := by
  obtain ⟨l,n,p,h,rfl⟩ := b
  rcases a with ⟨e,rfl⟩|⟨i,q,g,rfl⟩
  · exact ⟨l,n,fun j a => (p _ a).1,by omega,one_mul _⟩
  refine ⟨i::l,?_,?_,?_,?_⟩
  · rw [List.map_cons,List.nodup_cons,q]
    refine ⟨?_,n⟩
    intro e
    obtain ⟨j,t,v⟩ := List.mem_map.mp e
    exact (p _ t).2 v
  · intro j t
    rcases List.mem_cons.mp t with rfl|e
    · rwa [q]
    exact (p _ e).1
  · rw [List.map_cons,List.sum_cons]
    omega
  · rw [List.map_cons,List.prod_cons]

theorem product_span (A B P : Set (Channel F I)) (h : ∀ x ∈ A, ∀ y ∈ B, x*y ∈ P)
    (a : x ∈ span F A) (b : y ∈ span F B) : x*y ∈ span F P := by
  have k : span F A ≤ (span F P).comap (LinearMap.mulRight F y) := by
    refine span_le.mpr ?_
    intro i m
    have l : span F B ≤ (span F P).comap (LinearMap.mulLeft F i) :=
      span_le.mpr (fun j n => subset_span (h i m j n))
    exact l b
  exact k a

theorem Covers.expand (cover : Covers Q T o v r)
    (sub : S ⊆ T) (h : Use Q S J w b x y) :
    y ∈ span F (runs o v r S J.card) := by
  induction h with
  | empty S => exact subset_span ⟨[],List.nodup_nil,by simp,by simp,rfl⟩
  | @take S i w b u d x y z t A B ik q _ ih =>
    apply product_span _ _ _ _ (cover _ (sub ik) A y ⟨_,_,_,q⟩)
      (ih (Set.sdiff_subset.trans sub))
    intro g l f p
    exact runs_multiply ik (by exact_mod_cast card_union_le A B) l p

end NR15.Tier.Tree
