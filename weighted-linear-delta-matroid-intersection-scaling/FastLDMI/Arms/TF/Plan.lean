import FastLDMI.Arms.TF.Best
import FastLDMI.Arms.TF.Active

/-! # Correctness of the ordered terminal schedule -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

variable {I V K : Type} [Fintype I] [LinearOrder I] [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {f g x y r : V → K} {A : Site V K}
    {s t u q : Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {D E : List (Slot V K)} {v : I → V → K} {d : I → Finset V}
    {a b w : Finset I} {i j : I} {C : Board I K}

variable {T : List (I × I)} {z : I × I} {l : List (Label I K)} {b' : Label I K}

structure Plan (h : V → V) (B : Matrix V V K) (A : Site V K)
    (v : I → V → K) (d : I → Finset V) (L : List (Band I V K))
    (C : Board I K) (T : List (I × I)) : Prop where
  large : 2 < A.zone.card
  active : A.Active h B
  slice : Slice h B A.zone (sites L)
  ready : Ready h B v d L
  grid : Grid B A.normal v L C
  schedule : Schedule L T

namespace Plan

theorem silent (p : Plan h B A v d L C T) (axis : Axis V) (r : Printed C T l)
    (q : QuietList (row v g) l) : ¬hit h B A.zone A.normal g := by
  have z : Later h B A g A.zone := by
    refine Grid.later (P := []) p.grid p.ready p.active axis p.slice (.nil _)
      p.slice.march (fun X m i n b => ?_)
    exact r.silent _ q _ (p.schedule.has m n) _ (subset_univ b)
  rintro ⟨s,n,w,y⟩
  have u := nonempty_of_test y
  obtain ⟨i,t⟩ := u
  exact z _ ⟨n,w,⟨_,t⟩⟩ (not_disjoint_iff.mpr ⟨_,t,n t⟩) y

theorem first (p : Plan h B A v d L C T) (axis : Axis V)
    (q : FirstPair (symbols C) (row v g) univ T z)
    (o : Opt (cols C v g) univ (cols C v g z.1) (cols C v g z.2) w) :
    Maximal h B A g (decode d w z.2) := by
  obtain ⟨b,r,e,n⟩ := q
  obtain ⟨X,m,y,i⟩ := (p.schedule.tags z).mp (by rw [e];simp)
  have higher (Y) (u : Y ∈ L) j (k : j ∈ Y.via) (l : z.2 < j) (a) :
      ¬Pass C v g Y j a :=
    n _ (p.schedule.higher e u k l) _ (subset_univ a)
  rw [y] at o
  obtain ⟨P,R,rfl⟩ := List.append_of_mem m
  have t := p.slice.march
  rw [sites,List.map_append,List.map_cons] at t
  obtain ⟨s,v',w'⟩ := t.split
  obtain ⟨u,a,rfl,c,w'⟩ := w'.step
  have l : March h B A.zone (sites (P ++ [X])) u := by
    rw [sites,List.map_append,List.map_singleton]
    exact v'.join (.cons a rfl c (.nil _))
  have eq : (P ++ [X]) ++ R = P ++ X :: R := by simp
  have d : Later h B A g u := by
    refine Grid.later (eq.symm ▸ p.grid) (eq.symm ▸ p.ready) p.active axis
      (eq.symm ▸ p.slice) l w' ?_
    intro Y j k z
    exact higher Y (List.mem_append_right _ (.tail _ j)) k z
      ((p.grid.aligned.split.2.1.cons.1 _ j).via i z)
  exact (p.grid.gate p.ready p.active axis p.slice v' d).finish i o (higher X m)

theorem decode_lead (p : Plan h B A v d L C T) (axis : Axis V)
    (r : Printed C T l) (q : Leading (row v g) b' l)
    {k : ℕ} (m : Replay (symbols C) b'.2.stack ∅ 0 w k) :
    Maximal h B A g (decode d w b'.1.2) := by
  obtain ⟨s,y,_⟩ := r.first _ _ q _ _ m
  exact p.first axis s y

end Plan
end FastLDMI.Arms.TF
