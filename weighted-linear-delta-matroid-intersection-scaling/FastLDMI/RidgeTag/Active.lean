import FastLDMI.Crossing.Strict
import FastLDMI.Small.Spec
import FastLDMI.Clip.Certified

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.RidgeTag
open Polar Bundle Arbor Unroll
noncomputable section
variable {V K U W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
  {P Q : Input V K} {C : V → Prop} {h k : V} {e : U → V} {d : W → V}
  {L M O N A : Matrix V V K} {D : Finset V} {x : Bed V K} {y : Store V K}
  {l : ℤ} {q r : V → ℤ} {f g : V → K} {τ : Twig V K} {i j : V}
  {X : Prop}


structure Prior (P : Input V K) (D : Finset V) : Prop where
  inv : Function.Involutive P.mate
  strict : Crossing.Separates P D P.pay 1

theorem empty_exact (v : Face P C h q L) (s : Span C e) :
    (P.tile e q L).Exact ∅ (graph ∅ 0) := by
  obtain ⟨j,w⟩ := s.fill _ v.center
  have a := v.good s j w
  have hf : (P.tile e q L).fee ∅ = 0 := by simp [Input.tile,cost]
  have t := coord_layer ∅ (P.tile e q L).q (K:=K)
  rw [score_eq,show cost (P.tile e q L).q ∅ = 0 from sum_empty,
    ← hf] at t
  exact Polar.Layer.change t (vertical_empty (screen_projects _ _) a.iso).symm (Same.refl _)

theorem prior_active (a : Prior P D) (b : Alt P.mat) (v : Face P C h q L)
    (o : ∀ i, C i → P.mate i ≠ i) (m : ∃ i ∈ D, C i) (s : Span C e)
    (t : (P.tile e q L).Attains (partOf e D)) :
    Tier.Track.Active (P.tile e q L) (partOf e D) := by
  obtain ⟨_,R,w⟩ := t
  refine ⟨_,w,?_⟩
  intro z
  have u := (Polar.Layer.test (w.change z) ∅).mp (graph_shows ∅ 0)
  have p := ((screen_display (v.unit s) (skew_sub b e)).test
    (screen_iso (v.unit s) (skew_sub b e)) (partOf e D)).mp u.1
  let H := (partOf e D).image e
  have hs (i : V) : i ∈ H ↔ i ∈ D ∧ C i := by
    simp only [H,mem_image,partOf_mem]
    constructor
    · rintro ⟨j,h,rfl⟩
      exact ⟨h,s.mem j⟩
    rintro ⟨h,c⟩
    obtain ⟨j,rfl⟩ := s.fill _ c
    exact ⟨_,h,rfl⟩
  have cl : Crossing.Stable P.mate H := by
    intro i
    rw [hs,hs,a.strict.stable i]
    exact and_congr_right fun _ => ⟨v.mate _,fun p => a.inv i ▸ v.mate _ p⟩
  obtain ⟨i,m,n⟩ := m
  have lo := a.strict.lower H (fun i h => ((hs _).mp h).1) ⟨i,(hs _).mpr ⟨m,n⟩⟩ cl
    (fun j hj => o _ ((hs _).mp hj).2)
    ((reg_image (A:=P.mat.submatrix e e) s.inj (fun _ _ _ _ => rfl)).mpr p)
  have l := u.2
  rw [score_eq,show cost (P.tile e q L).q ∅ = 0 from sum_empty,Table.cap] at l
  have fee : (P.tile e q L).fee (partOf e D) = ∑ i ∈ H, P.pay i := by
    rw [show H = (partOf e D).image e from rfl,sum_image s.inj.injOn]
    rfl
  omega


end
end FastLDMI.RidgeTag
