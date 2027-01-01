import FastLDMI.Arms.TJ.Crowd.Wall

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

def Faces (B : Matrix V V K) (l : List V) (C : V → V → K) (v : I → V → K)
    (P : List (Band I V K)) (J : V → Board I K) :=
  ∀ j ∈ l, Grid B (C j) v P (J j)

theorem gate (w : Faces B l C v (P ++ X :: L) J)
    (p : Ready h B v z (P ++ X :: L)) (a : Span h B s l C) (axis : Axis V)
    (m : Slice h B s (sites (P ++ X :: L)))
    (t : March h B s (sites P) (X.site.zone ∪ u))
    (g : Silent h B s l C r u) (n : j ∈ l) :
    Gate h B (SiteOf s C j) r v z P X u (J j) := by
  have k : X ∈ P ++ X :: L := by simp
  have b := (m.march.member (X:=X.site) (List.mem_map_of_mem k)).1
  have q := m.clean
  rw [sites,List.map_append,List.map_cons] at m
  have y := fork axis a m
  have e := w j n
  refine ⟨q,t,b,g _ n,y.wall q a t b g n,fun _ h => p _ (List.mem_append_left _ h),
    p _ k,e.aligned.split.1,?_,e.upper _⟩
  have z := e.toScreen
  rw [← List.singleton_append,← List.append_assoc] at z
  exact z.front

theorem later (w : Faces B l C v (P ++ L) J)
    (p : Ready h B v z (P ++ L)) (a : Span h B s l C) (axis : Axis V)
    (m : Slice h B s (sites (P ++ L)))
    (t : March h B s (sites P) u) (q : March h B u (sites L) ∅)
    (e : ∀ X ∈ L, ∀ i ∈ X.via, ∀ j ∈ l, ∀ b, ¬Pass (J j) v r X i b) :
    Silent h B s l C r u := by
  induction L generalizing P u with
  | nil =>
    rw [q.last];exact fun _ _ _ _ n => (n (disjoint_empty_right _)).elim
  | cons X L ih =>
    obtain ⟨u',x,rfl,y,t'⟩ := q.step
    have b : March h B s (sites (P ++ [X])) u' := by
      rw [sites,List.map_append,List.map_singleton]
      exact t.join (.cons x rfl y (.nil _))
    have h : (P ++ [X]) ++ L = P ++ X :: L := by simp
    have z := ih (h.symm ▸ w) (h.symm ▸ p) (h.symm ▸ m)
      b t' (fun _ n => e _ (.tail _ n))
    intro j n
    exact (gate w p a axis m t z n).fail (fun i u => e X (.head _) _ u j n)

end Group

end
end FastLDMI.Arms.TJ
