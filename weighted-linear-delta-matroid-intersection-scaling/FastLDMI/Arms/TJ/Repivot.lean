import FastLDMI.Arms.TJ.Rotate

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TJ
open Polar TF
noncomputable section
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t u : Finset V} {r x y g : V → K}
    {X Y : Site V K} {P L R : List (Site V K)} {i j d : V} {n : ℕ}
    {F : Book V K n} {f : Site V K → V} {a : K}


variable {G : I → Site V K} {U : Finset I}

theorem turn_poured (v : Poured h B s G U P t) (f : Site V K → V)
    (u : ∀ X ∈ P, Turn X (f X)) :
    Poured h B s (turns f ∘ G) U (P.map (turns f)) t := by
  refine ⟨turn_march v.march f u,?_,v.rest⟩
  intro Y
  rw [List.mem_map]
  constructor
  · rintro ⟨X,m,rfl⟩
    obtain ⟨i,n,rfl⟩ := (v.cover _).mp m
    exact ⟨i,n,rfl⟩
  rintro ⟨i,n,rfl⟩
  exact ⟨_,(v.cover _).mpr ⟨i,n,rfl⟩,rfl⟩

theorem turn_slice (v : Slice h B s L) (f : Site V K → V)
    (u : ∀ X ∈ L, Turn X (f X)) : Slice h B s (L.map (turns f)) := by
  induction v with
  | nil c => exact .nil c
  | one c a k =>
    have b := u _ (.head _)
    exact .one (X := turns f _) c (b.active a) k
  | @join s t v x g L P R G U n m c z w o _ _ e k =>
    have p (X : Site V K) (a : X ∈ P) :=
      u X (List.mem_append_left R (List.mem_append_left L a))
    rw [List.map_append,List.map_append]
    exact .join n m c z (turn_survey (f := f) w (fun i a =>
      p (G i) ((o.cover _).mpr ⟨i,a,rfl⟩))) (turn_poured o f p)
      (e (fun _ a => u _ (List.mem_append_left _ (List.mem_append_right _ a))))
      (k (fun _ a => u _ (List.mem_append_right _ a)))


end
end FastLDMI.Arms.TJ
