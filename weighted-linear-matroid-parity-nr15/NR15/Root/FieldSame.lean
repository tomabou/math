import NR15.Root.FieldYard

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Fieldwork
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {S T U Q R X Y Z : Finset I}
    {h k : I → I} {ρ : I → ℕ} {i j l : I}
    {x y f g : I → F}

theorem rechoice (a : ∀ i, h (h i) = h i) (v : Path.Choice h id X)
    (e : ∀ i ∈ X, h i = k i) : Path.Choice k id X := by
  intro i m
  obtain ⟨j,b,n,q⟩ := v i m
  have t := (q j b).mpr (Or.inr rfl)
  rw [← e _ m]
  refine ⟨j,(e _ t).symm.trans b,n,?_⟩
  intro l d
  refine ⟨fun u => (q _ ((e _ u).trans d)).mp u,?_⟩
  rintro (rfl|rfl)
  · exact (q _ (a _)).mpr (Or.inl rfl)
  exact t

theorem reweak (a : Weak h ρ X Y)
    (e : ∀ i ∈ X, h i = k i) (f : ∀ i ∈ Y, h i = k i) : Weak k ρ X Y := by
  intro i m
  rcases a i m with y|⟨j,n,d,r⟩
  · exact .inl y
  exact .inr ⟨j,n,by rw [← f _ n,← e _ m,d],r⟩

structure Same (K : Matrix I I F) (h : I → I) (B : Matrix I I F)
    (k : I → I) (S : Finset I) : Prop where
  old : ∀ i, h (h i) = h i
  now : ∀ i, k (k i) = k i
  own : ∀ i ∈ S, h i = k i
  value : ∀ X, Live h S X → ∀ i ∈ X, ∀ j ∈ X, K i j = B i j

namespace Same
variable (a : Same K h B k S)
include a

theorem live (l : Live h S X) : Live k S X :=
  ⟨l.1,rechoice a.old l.2.1 (fun _ m => a.own _ (l.1 m)),l.2.2⟩

theorem symm : Same B k K h S :=
  ⟨a.now,a.old,fun _ m => (a.own _ m).symm,
   fun _ l _ m _ n => (a.value _ ⟨l.1,rechoice a.now l.2.1
    (fun _ p => (a.own _ (l.1 p)).symm),l.2.2⟩ _ m _ n).symm⟩

theorem rad (l : Live h S X) (r : Rad K X x) : Rad B X x := by
  refine ⟨r.1,fun i m => ?_⟩
  rw [← r.2 i m]
  change B i ⬝ᵥ x = K i ⬝ᵥ x
  rw [dotProduct_comm,dotProduct_comm (K i)]
  exact dot_on r.1 fun _ n => (a.value _ l i m _ n).symm

theorem ray (l : Live h S X) (r : Ray K X f x) : Ray B X f x :=
  ⟨a.rad l r.rad,r.orth,r.ne,fun _ t => r.gen _ (a.symm.rad (a.live l) t)⟩

theorem hit (l : Live h S X) (r : Hit K X f g) : Hit B X f g :=
  fun _ t => r _ (a.symm.rad (a.live l) t)

theorem won (r : Won (Realizes K h S f) g X) :
    Won (Realizes B k S f) g X := by
  obtain ⟨x,⟨l,t⟩,n⟩ := r
  exact ⟨x,⟨a.live l,a.ray l t⟩,n⟩

theorem fill (r : Filled K h S f) : Filled B k S f :=
  fun g y => r g fun X m z => y X (a.live m) (a.hit m z)

end Same

end NR15.Root.Fieldwork
