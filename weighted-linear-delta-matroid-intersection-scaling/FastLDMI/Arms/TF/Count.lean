import FastLDMI.Arms.TF.Plan

/-! # Exactly one numerical position per axis, counting the transit and cap positions -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

variable {I V K : Type} [Fintype I] [LinearOrder I] [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {f g x y r : V → K} {A : Site V K}
    {s t u q : Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {D E : List (Slot V K)} {v : I → V → K} {d : I → Finset V}
    {a b w : Finset I} {i j : I} {C : Board I K}

def allPos : List (Band I V K) → Finset I
  | [] => ∅
  | X :: P => X.full ∪ allPos P

omit [Fintype I] [Fintype V] [DecidableEq V] [Field K] in
theorem allPos_mem : i ∈ allPos P ↔ ∃ X ∈ P, i ∈ X.full := by
  induction P with
  | nil => simp [allPos]
  | cons X P ih => simp [allPos,ih]

omit [Fintype I] in
theorem allPos_card (u : Aligned P) (p : Ready h B v d P)
    (m : March h B s (sites P) ∅) : (allPos P).card = s.card := by
  induction P generalizing s with
  | nil => rw [m.last];rfl
  | cons X P ih =>
    obtain ⟨t,_,rfl,c,l⟩ := m.step
    have k : Disjoint X.full (allPos P) := by
      refine disjoint_left.mpr (fun i n z => ?_)
      obtain ⟨Y,r,y⟩ := allPos_mem.mp z
      exact lt_irrefl i (u.cons.1 _ r i n i y)
    have y := p _ (.head _)
    rw [allPos,card_union_of_disjoint k,card_union_of_disjoint c.disjoint,
      ih u.cons.2 (fun _ m => p _ (.tail _ m)) l,Band.full,card_insert_of_notMem y.sep,y.dim]

theorem Plan.dim {T : List (I × I)} (p : Plan h B A v d L C T) :
    Fintype.card I = A.zone.card := by
  have z : allPos L = univ := eq_univ_of_forall (fun i => allPos_mem.mpr (p.grid.all i))
  rw [← allPos_card p.grid.aligned p.ready p.slice.march,z,card_univ]

end FastLDMI.Arms.TF
