import NR15.Tier.OAPeak
/-! Concatenation of independent emitted lists from disjoint
coordinate intervals. No numerical rank test is needed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.OA
open NR53 NR53.Skew Matrix Finset NR15.Root.Schur
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.Spine
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I} {ρ ι κ : I → ℕ}
  {S T Q U X Y Z : Finset I} {f c g x y : I → F} {i j : I}
  {A B C : Sequence I F} {v : Note I F}

open NR15.Flag.Ordered.TF (emitted)
open Submodule

structure Rows (S : Finset I) (A : Sequence I F) : Prop where
  space : ∀ v ∈ A, On S v.1
  indep : LinearIndependent F (emitted A)

theorem supported (s : Stars K h) (a : Normal K h S f ρ A)
    (m : LinearIndependent F (emitted A)) : Rows S A := by
  refine ⟨fun v d i n => ?_,m⟩
  have p := (a.complete s (g:=axis F i)).mpr (by
    intro X g t
    obtain ⟨x,r,m⟩ := t.ray (flat_choice s g.2.1 g.2.2)
    rw [axis_dot] at m
    exact m (r.rad.1 _ (fun u => n (g.1 u))))
  simpa using p _ d

def part (F : Type) [Field F] (S : Finset I) : (I → F) →ₗ[F] I → F where
  toFun x i := if i ∈ S then x i else 0
  map_add' x y := by ext i;by_cases u : i ∈ S <;> simp [u]
  map_smul' a x := by ext i;by_cases u : i ∈ S <;> simp [u]

theorem part_self (p : On S x) : part F S x = x := by
  funext i
  by_cases u : i ∈ S <;> simp [part,u]
  exact (p i u).symm

theorem part_zero (p : On T x) (d : Disjoint S T) : part F S x = 0 := by
  funext i
  by_cases u : i ∈ S
  · have t := p i (fun y => disjoint_left.mp d u y)
    simp [part,u,t]
  simp [part,u]

theorem cons :
    LinearIndependent F (emitted (v::A)) ↔
    LinearIndependent F (emitted A) ∧ v.1 ∉ span F (Set.range (emitted A)) :=
  linearIndependent_finSucc

namespace Rows

theorem nil (F I : Type) [Field F] (S : Finset I) : Rows (F:=F) S [] :=
  ⟨by simp,by
    let _ : IsEmpty (Fin (([] : Sequence I F).length)) := by simp
    exact linearIndependent_empty_type⟩

theorem append (a : Rows S A) (b : Rows T B) (d : Disjoint S T) :
    Rows (S ∪ T) (A ++ B) := by
  induction A with
  | nil =>
    exact ⟨fun v m => (b.space v m).mono subset_union_right,b.indep⟩
  | cons v A ih =>
    obtain ⟨x,n⟩ := cons.mp a.indep
    have t : Rows S A := ⟨fun _ m => a.space _ (List.mem_cons_of_mem _ m),x⟩
    specialize ih t
    have l := a.space v List.mem_cons_self
    rw [List.cons_append]
    refine ⟨?_,cons.mpr ⟨ih.indep,?_⟩⟩
    · intro w m
      rcases List.mem_cons.mp m with rfl|z
      · exact l.mono subset_union_left
      exact ih.space _ z
    intro h
    apply n
    rw [← part_self l]
    suffices r : span F (Set.range (emitted (A ++ B))) ≤
        (span F (Set.range (emitted A))).comap (part F S) from r h
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    let u := (A ++ B).get i
    change part F S u.1 ∈ span F (Set.range (emitted A))
    rcases List.mem_append.mp (List.get_mem (A ++ B) i) with m|m
    · rw [part_self (t.space _ m)]
      obtain ⟨j,y⟩ := List.mem_iff_get.mp m
      exact subset_span ⟨j,congrArg Prod.fst y⟩
    rw [part_zero (b.space _ m) d]
    exact zero_mem _

end Rows
end NR15.Tier.OA
