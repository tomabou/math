import FastLDMI.Global.Finder.Interior

/-! # A physical opening removes exactly one path record -/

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

theorem path_release (t : Pending P x L) (C : Finset V) (i : V) :
    path C (release x) i =
      match below x i with
      | some _ => (path C x i).tail
      | none => path C x i := by
  have p := below_eq (t.same i)
  have k : (release x).nodes ((release x).m i) =
      match below x i with
      | some (y,_) => y.nodes (y.m i)
      | none => x.nodes (x.m i) := by
    change Arbor.recover x (scatter x i) = _
    rw [Arbor.recover,p]
    cases b : below x i <;> simp [scatter,b]
  rw [path,k]
  cases b : below x i with
  | none =>
    have m : Meter.group C (release x).m ((release x).m i) = Meter.group C x.m (x.m i) := by
      ext j
      simp only [Meter.group,mem_filter,release]
      exact and_congr_right fun _ => ⟨fun z => by_contra fun n => t.apart n z,fun v => by
        simp only [scatter,below_eq v,b,v]⟩
    rw [m,show (release x).m i = x.m i from by simp [release,scatter,b]]
    rfl
  | some e =>
    obtain ⟨y,f⟩ := e
    have m : Meter.group C (release x).m ((release x).m i) =
        Meter.group (Meter.group C x.m (x.m i)) y.m (y.m i) := by
      ext j
      simp only [Meter.group,mem_filter,release,and_assoc]
      refine and_congr_right fun _ => ?_
      constructor
      · intro z
        have v : x.m j = x.m i := by_contra fun n => t.apart n z
        exact ⟨v,by simpa only [scatter,below_eq v,b] using z⟩
      rintro ⟨v,w⟩
      simp only [scatter,below_eq v,b,w]
    rw [m,show (release x).m i = y.m i from by simp [release,scatter,b]]
    unfold path
    unfold below at b
    cases w : x.nodes (x.m i) with
    | point | pair => simp [w,packet] at b
    | fork l g u a =>
      rw [w,packet] at b
      split at b
      · obtain ⟨rfl,rfl⟩ := b
        rfl
      contradiction

end Path

end
end FastLDMI.Global.Finder
