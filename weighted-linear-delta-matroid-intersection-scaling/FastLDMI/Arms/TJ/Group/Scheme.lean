import FastLDMI.Arms.TJ.Group.Rank

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Group

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K}
    {s t u v w D : Finset V} {g f x y r : V → K} {j k : V}
    {P M L R : List (Site V K)} {X Y : Site V K}
    {C : V → V → K} {l : List V}

open Portal


variable {I : Type} [Fintype I] [LinearOrder I] {v : I → V → K}
    {z : I → Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {a b : Finset I} {i p : I} {J : V → Board I K} {T : List (I × I)}

open Crowd

structure Scheme (h : V → V) (B : Matrix V V K) (s : Finset V)
    (l : List V) (C : V → V → K) (v : I → V → K)
    (z : I → Finset V) (L : List (Band I V K))
    (J : V → Board I K) (T : List (I × I)) : Prop where
  distinct : l.Nodup
  span : Span h B s l C
  slice : Slice h B s (sites L)
  ready : TF.Ready h B v z L
  faces : Faces B l C v L J
  order : Schedule L T

namespace Scheme

theorem miss (y : Scheme h B s l C v z L J T) (d : Axis V)
    (e : ∀ X ∈ L, ∀ i ∈ X.via, ∀ j ∈ l, ∀ b, ¬Pass (J j) v r X i b) : blank s r := by
  have b := later (P:=[]) y.faces y.ready y.span d y.slice (.nil _) y.slice.march e
  apply y.span
  rintro j m ⟨t,q,w,g⟩
  obtain ⟨i,u⟩ := nonempty_of_test g
  exact b j m t ⟨q,w,⟨i,u⟩⟩ (not_disjoint_iff.mpr ⟨_,u,q u⟩) g

theorem first (y : Scheme h B s l C v z L J T) (d : Axis V)
    (m : X ∈ L) (n : i ∈ X.via) (e : Score l J v r X i j a)
    (higher : ∀ Y ∈ L, ∀ p ∈ Y.via, i < p → ∀ k ∈ l, ∀ b, ¬Pass (J k) v r Y p b) :
    Wins h B s l C r j (decode z a i) := by
  obtain ⟨P,R,rfl⟩ := List.append_of_mem m
  have t := y.slice.march
  rw [sites,List.map_append,List.map_cons] at t
  obtain ⟨s',v',w'⟩ := t.split
  obtain ⟨u,a',rfl,c,w'⟩ := w'.step
  have t : March h B s (sites (P ++ [X])) u := by
    rw [sites,List.map_append,List.map_singleton]
    exact v'.join (.cons a' rfl c (.nil _))
  have eq : (P ++ [X]) ++ R = P ++ X :: R := by simp
  have g : Silent h B s l C r u := by
    refine later (eq.symm ▸ y.faces) (eq.symm ▸ y.ready) y.span d
      (eq.symm ▸ y.slice) t w' ?_
    intro Y b k l
    exact higher Y (List.mem_append_right _ (.tail _ b)) k l
      (((y.faces _ e.source).aligned.split.2.1.cons.1 _ b).via n l)
  exact win (fun _ b => gate y.faces y.ready y.span d y.slice v' g b) n e (higher _ m)

end Scheme

end Group

end
end FastLDMI.Arms.TJ
