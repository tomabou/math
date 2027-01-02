import NR15.Root.HollowSocket

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hollow
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I O J : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype O] {K B : Matrix I I F} {S T U Q R : Finset I}
    {f g h x y a b p z : I → F} {r : F} {i k : I}
    {v : J → I → F} {u : O → I → F} {d : J → F} {H : Matrix O J F}

inductive Expand (K : Matrix I I F) (D : Finset I) (Q : Finset I) : Finset I → Prop
  | refl : Expand K D Q Q
  | more {T : Finset I} {i k : I}
      (prev : Expand K D Q T) (socket : Socket K i k) (hidden : i ∈ D)
      (away : Disjoint ({i,k} : Finset I) T) : Expand K D Q ({i,k} ∪ T)

variable {D : Finset I}

theorem Expand.strong (e : Expand K D Q T)
    (l : ∀ i ∈ D, f i = 0) (h : ∀ i ∈ D, g i = 0)
    (p : Hit K T f g) : Hit K Q f g := by
  induction e with
  | refl => exact p
  | more _ a m d ih =>
    apply ih
    intro z r t o
    obtain ⟨x,w,q,b⟩ := lift_socket a d r
    exact b (p x w ((q _ (l _ m)).trans t) ((q _ (h _ m)).trans o))

theorem expand_set (u : I → I) (w : ∀ i ∈ D, Socket K i (u i))
    (z : ∀ i ∈ D, Disjoint ({i,u i} : Finset I) T)
    (g : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint ({i,u i} : Finset I) {j,u j}) :
    Expand K D T ((D.biUnion fun i => {i,u i}) ∪ T) := by
  suffices ∀ S ⊆ D, Expand K D T ((S.biUnion fun i => {i,u i}) ∪ T) from this D Subset.rfl
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simpa using (Expand.refl : Expand K D T T)
  | @insert i S n ih =>
    intro t
    have h := t (mem_insert_self ..)
    have b := (subset_insert _ _).trans t
    rw [biUnion_insert,union_assoc]
    refine .more (ih b) (w _ h) h (disjoint_union_right.mpr ⟨?_,z _ h⟩)
    refine disjoint_left.mpr ?_
    intro x k m
    obtain ⟨j,p,r⟩ := mem_biUnion.mp m
    exact disjoint_left.mp (g _ h _ (b p) (fun e => n (e.symm ▸ p))) k r

end NR15.Root.Hollow
