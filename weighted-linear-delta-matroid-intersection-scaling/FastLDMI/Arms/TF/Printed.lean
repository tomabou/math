import FastLDMI.Arms.TF.Sheet
import FastLDMI.Arms.TF.Place

/-! # Result and primitive cost of the comparison stage -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

variable {I V K : Type} [Fintype I] [LinearOrder I] [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {f g x y r : V → K} {A : Site V K}
    {s t u q : Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {D E : List (Slot V K)} {v : I → V → K} {d : I → Finset V}
    {a b w : Finset I} {i j : I} {C : Board I K}

variable [DecidableEq K] {T : List (I × I)} {l : List (Label I K)}
    {F : Book V K l.length} {k : Fin l.length} {o : Order I} {n : ℕ}

structure Complete (h : V → V) (B : Matrix V V K) (A : Site V K)
    (v : I → V → K) (d : I → Finset V) (L : List (Band I V K))
    (C : Board I K) (T : List (I × I)) (l : List (Label I K))
    (F : Book V K l.length) : Prop extends Plan h B A v d L C T, Sheet C v d l F where
  printed : Printed C T l
  rule : F.Rule h B A

omit [DecidableEq K] in
theorem Plan.volume (p : Plan h B A v d L C T) :
    Dag.volume I T ≤ 2 * (A.zone.card+1) := by
  have := p.schedule.small
  unfold Dag.volume
  rw [p.dim] at *
  omega

theorem Plan.compile (p : Plan h B A v d L C T) (o : Order I) :
    ∃ l n, Compile o C T l n :=
  compile_terminates (p.grid.base p.ready p.slice p.active p.large).1 o T

theorem Plan.built (p : Plan h B A v d L C T) (axis : Axis V)
    (x : Compile o C T l n) :
    n ≤ 14000000*(A.zone.card+1)^2 ∧ ∃ F, Complete h B A v d L C T l F := by
  obtain ⟨b,e⟩ := p.grid.base p.ready p.slice p.active p.large
  obtain ⟨r,t⟩ := x.sound b e
  obtain ⟨F,m⟩ := sheet_exists b.upper v d l
  refine ⟨t.trans ((Nat.mul_le_mul_left _ p.volume).trans ?_),F,p,m,r,m.rule p axis r⟩
  rw [p.dim];exact le_of_eq (by ring)

namespace Complete

omit [DecidableEq K] in
theorem eval (s : Complete h B A v d L C T l F) (r : V → K) :
    (evaluate (row v r) l).result = List.ofFn (fun i => r ⬝ᵥ F.arm i) ∧
    (evaluate (row v r) l).time ≤ 360*(A.zone.card+1) := by
  obtain ⟨y,k⟩ := s.printed.eval (row v r)
  refine ⟨?_,k.trans ((Nat.mul_le_mul_left _ s.volume).trans (le_of_eq (by ring)))⟩
  rw [y]
  apply List.ext_get
  · simp
  intro i h₁ h₂
  have n : i < l.length := by simpa using h₁
  simpa using (s.dot r ⟨i,n⟩).symm

theorem recover (s : Complete h B A v d L C T l F) (o : Order I) (k : Fin l.length) :
    ∃ w n, Recover o C (l.get k) w n := recover_terminates (s.grid.upper _) o _

theorem recovered (s : Complete h B A v d L C T l F)
    (q : Recover o C (l.get k) w n) :
    F.pick k = decode d w (l.get k).1.2 ∧ n ≤ 12000000*(A.zone.card+1)^2 := by
  obtain ⟨r,y⟩ := s.rule.usable k
  obtain ⟨_,e,z⟩ := q.sound (s.grid.upper _) s.printed (s.lead y)
  obtain ⟨b,i,g,p⟩ := s.pick k
  obtain ⟨_,t,_⟩ := s.printed.first _ _ (s.lead y) _ _ g
  have h := against (t.best _ e.live e.two) (e.best _ t.live t.two)
  refine ⟨by rwa [← h],z.trans ((Nat.mul_le_mul_left _ s.volume).trans ?_)⟩
  rw [s.dim];exact le_of_eq (by ring)

end Complete
end FastLDMI.Arms.TF
