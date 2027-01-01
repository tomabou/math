import FastLDMI.Global.Finder.Lost

/-! # Pricing path loss by a shared depth or any of its order statistics -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Finder
open Polar Arbor
noncomputable section

namespace Path
open Stability FastLDMI.Motion Isle
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P Q : Arbor.Input V K} {h i j k : V} {L M N : Matrix V V K}
    {C D E : Finset V} {q : V → ℤ} {f : V → K} {x y z : Store V K}
    {d : FastLDMI.Motion.Decision V K} {a : V → Twig V K} {b : Bed V K} {u l p : ℤ}
    {τ : Twig V K} {n r A : ℕ}

namespace Tide

theorem refl (C : Finset V) (x : Store V K) : Tide C x x 0 :=
  fun _ _ => ⟨0,le_rfl,Loss.refl _,fun _ _ => by simp⟩

theorem trans (a : Tide C x y u) (b : Tide C y z l) : Tide C x z (u+l) := by
  intro i p
  obtain ⟨s,q,v,e⟩ := a i p
  obtain ⟨t,r,w,g⟩ := b i p
  exact ⟨s+t,by omega,v.trans w,fun j k => by have := e j k; have := g j k; omega⟩

theorem joint_loss (a : Tide C x y u) (t : i ∈ C) (s : j ∈ C) :
    Loss (joint x i j + u - joint y i j) (path C x i) (path C y i) := by
  obtain ⟨_,_,v,e⟩ := a i t
  exact v.mono (by have := e j s; omega)

theorem rank_loss (a : Tide C x y u) (t : i ∈ C) (n : ℕ) :
    Loss (Meter.above n C x i + u - Meter.above n C y i) (path C x i) (path C y i) := by
  obtain ⟨s,q,v,e⟩ := a i t
  have p : Meter.above n C y i ≤ Meter.above n C x i + (u-s) := by
    refine Meter.rank_mono (Nat.succ_pos n) (sub_nonneg.mpr q) fun t _ => card_le_card ?_
    intro j h
    obtain ⟨w,p⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨w,sub_le_iff_le_add.mpr (p.trans (e j w))⟩
  exact v.mono (by omega)

theorem move (z : Isle.Scene P C x L) (a : Hunt.Action x.m x.B x.q p f C d) :
    Tide C x (Grove.clean C P.mate x d 1) 1 := by
  intro i w
  have t := Grove.Unit.interim z a
  have h := path_layer (z.change a) C P.mate i
  have e : path C (Grove.clean C P.mate x d 1) i =
      match below (Grove.layer C P.mate x d 1) i with
      | some _ => (path C (Grove.layer C P.mate x d 1) i).tail
      | none => path C (Grove.layer C P.mate x d 1) i := by
    rw [Grove.clean,path_trim,Grove.next,path_release t] <;>
      cases below (Grove.layer C P.mate x d 1) i <;> rfl
  by_cases k : below (Grove.layer C P.mate x d 1) i = none
  · rw [e,k]
    exact ⟨0,by decide,Loss.of_suffix h,fun j _ => by simpa using Meter.shift_clean z a i (mem_univ _) j (mem_univ _)⟩
  refine ⟨1,le_rfl,?_,?_⟩
  · rw [e]
    cases q : below (Grove.layer C P.mate x d 1) i with
    | none => contradiction
    | some =>
      apply (Loss.of_suffix h |>.trans (show Loss 1 _ _ from ⟨by decide,?_⟩)).mono
      · decide
      simp
  intro j _
  rw [Grove.clean,joint_trim,Grove.next,Meter.release_joint t,
    Meter.joint_layer C P.mate (subproblem C P).mate,sub_self,add_zero]
  exact pin_joint (z.change a) (pinned (z.change a) C P.mate i k) _

theorem walk (a : Brook.Trail P C x y u) : Tide C x y u := by
  induction a with
  | nil => exact Tide.refl _ _
  | unit z r => rw [r.eqn]; exact move z r.found
  | cat _ _ v w => exact v.trans w
end Tide

end Path

end
end FastLDMI.Global.Finder
