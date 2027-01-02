import NR15.Tier.ZaEcho
import NR53.WideLabTrialUnique
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Crop
open Matrix Finset Module Skew
open NR15.Height NR15.Tier.Track
open scoped Classical
variable {F I J : Type} [Field F]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {e : J ↪ I}
    {L Δ : Set I} {p π : I → ℤ}
    {B : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
    {G : Ext F (J → F) ≃ₗ[F] Ext F (J → F)}

theorem onto_incl (onto : Function.Surjective e) (x : I → F) :
    incl F e (take F e x) = x := by
  ext i
  obtain ⟨j,rfl⟩ := onto i
  exact congrFun (take_incl e (take F e x)) j

theorem push_onto (onto : Function.Surjective e) (x : Ext F (I → F)) :
    push (incl F e) (push (take F e) x) = x := by
  induction x using Wedge.induction with
  | scalar => simp
  | add _ _ h k => rw [map_add,map_add,h,k]
  | left a x h => rw [map_mul,map_mul,h,push_gen,push_gen,onto_incl onto]

theorem retain_response (onto : Function.Surjective e) {y : Ext F (I → F)}
    (hy : wipe y ≠ 0) : wipe (push (take F e) y) ≠ 0 := by
  intro h
  apply hy
  have g := congrArg (push (incl F e)) h
  rw [wipe_eq,vac_push,map_sub,push_onto onto,map_smul,map_one,map_zero] at g
  exact g

theorem word_push (F : Type) [Field F] (e : J ↪ I) (xs : List J) :
    push (incl F e) (term F xs) = term F (xs.map e) := by
  induction xs with
  | nil => exact map_one _
  | cons i l ih =>
    change push (incl F e) (gen F (axis F i) * term F l) =
      gen F (axis F (e i)) * term F (l.map e)
    rw [map_mul,push_gen,incl_axis,ih]

theorem echo_rename (onto : Function.Surjective e) (tr : Tracks e B G)
    (a : Echo Δ L π p 0 B) :
    Echo (e ⁻¹' Δ) (e ⁻¹' L) (π ∘ e) (p ∘ e) 0 G := by
  rintro ⟨i,y,d⟩
  obtain ⟨X,b,v,u,g,z,k⟩ := a ⟨e i,y,d⟩
  let f := Equiv.ofBijective e ⟨e.injective,onto⟩
  let Y := X.map f.symm
  have m : Y.map e = X := by
    simp [Y,List.map_map,show e ∘ f.symm = id from funext f.apply_symm_apply]
  have t : weight (π ∘ e) Y = weight π X := by
    rw [weight,weight,←List.map_map,m]
  have h : push (take F e) (B (term F X.reverse)) = G (term F Y.reverse) := by
    have r := word_push F e Y.reverse
    rw [List.map_reverse,m] at r
    rw [←r,tr,take_push]
  refine ⟨Y,b,push (take F e) v,u.map f.symm.injective,?_,?_,retain_response onto k⟩
  · intro j
    change j ∈ Y ↔ e j ∈ L ∧ e j ∈ Δ
    rw [←g,←m]
    exact (List.mem_map_of_injective e.injective).symm
  rw [t,←h]
  exact take_exposure e z

end NR53.Wedge.Spin.Crop
