import GMP.Capped.Policy
import GMP.Distance
import GMP.Greedy
import GMP.Reduction.Array
import GMP.Screen.Dispatch

/-!
# Three shortest gains, no packing valid on every subfamily

The first three labels A₀,A₁,A₂ contain the edges of the path 0123.
Each Aᵢ has a second edge uᵢvᵢ at fresh vertices. The spokes in Bᵢ
lead from 0 to uᵢ and vᵢ. Each Cᵢ subdivides a different edge of the
complementary path 2031, in the order 03, 02, 13.
All statements are about exchanges from S, independent of tie breaking
by the solver. The finite checks use the kernel.
-/

namespace GMP.Simultaneous

open Finset Instance
open scoped symmDiff

abbrev Labels := Finset (Fin 9)
abbrev Spot := Fin 9 × Bool

def data : Array ℕ := #[
  0,1,4,5, 1,2,7,8, 2,3,10,11,
  0,4,0,5, 0,7,0,8, 0,10,0,11,
  0,6,6,3, 0,9,9,2, 1,12,12,3]

def G := Endpoints.graph (by decide : Endpoints.Valid 13 9 data)
def S : Labels := {0,1,2}
def T : Labels := {3,4,5,6,7,8}

theorem simple : (∀ e : Spot, (G.edge e).1 ≠ (G.edge e).2) ∧
    ∀ e f : Spot, G.edge e = G.edge f ∨ G.edge e = (G.edge f).swap → e = f := by
  decide +kernel

/-! A direct forest test using the same component lemmas as the greedy pass. -/
open Greedy

private def inspect : List Spot → Color 13 × Bool
  | [] => (id,true)
  | e :: l =>
    let (c,b) := inspect l
    let x := c (G.edge e).1
    let y := c (G.edge e).2
    (merge c x y,b && decide (x ≠ y))

private theorem inspect_correct (l : List Spot) (h : l.Nodup) :
    Components G l.toFinset (inspect l).1 ∧
    ((inspect l).2 = true ↔ G.Forest l.toFinset) := by
  induction l with
  | nil =>
    simpa only [List.toFinset_nil,inspect] using
      And.intro (Components.empty G) (show true = true ↔ G.Forest ∅ from
        ⟨fun _ => by simp [Forest],fun _ => rfl⟩)
  | cons e l ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp h
    obtain ⟨c,b⟩ := ih tail
    have out : e ∉ l.toFinset := by simpa using fresh
    rw [List.toFinset_cons,inspect,c.insert_iff out,← b]
    exact ⟨c.after (.inl ⟨rfl,rfl⟩),by simp⟩

private def allSpots := (List.finRange 9).flatMap fun i => [(i,false),(i,true)]

private def valid (U : Labels) := (inspect (allSpots.filter fun e => e.1 ∈ U)).2

private theorem valid_iff (U : Labels) : valid U = true ↔ G.Feasible U := by
  have all : ∀ e : Spot, e ∈ allSpots := by decide
  have eq : (allSpots.filter fun e => decide (e.1 ∈ U)).toFinset = positions U := by
    ext e
    simp [all e]
  rw [valid,Feasible,← eq]
  exact (inspect_correct _ ((by decide : allSpots.Nodup).filter _)).2

theorem initial : G.Feasible S := (valid_iff S).mp (by decide +kernel)

theorem maximum : G.Maximum T := by
  refine ⟨(valid_iff T).mp (by decide +kernel), fun U h => ?_⟩
  have := G.feasible_bound h
  rw [show T.card = 6 by decide]
  omega

def choices : Finset Labels := {
  {0,3,6}, {0,3,7}, {1,4,6}, {1,4,7}, {1,4,8}, {2,5,6}, {2,5,8}}

/-- Exactly seven label changes increase the size by one within distance three. -/
theorem alternatives (D : Labels) :
    (D.card ≤ 3 ∧ UMP.Gain G.matrix S (S ∆ D)) ↔ D ∈ choices := by
  rw [UMP.Gain, ← G.feasible_iff_independent, show S.card + 1 = 4 by decide,
    ← valid_iff, @and_comm (valid (S ∆ D) = true) _]
  have list : (univ.filter fun X : Labels =>
      X.card ≤ 3 ∧ (S ∆ X).card = 4 ∧ valid (S ∆ X) = true) = choices := by decide +kernel
  rw [← list,mem_filter,and_iff_right (mem_univ D)]

private theorem length_three (D : Labels) (h : D ∈ choices) : D.card = 3 := by
  have eq : (choices.filter fun X => X.card ≠ 3) = ∅ := by decide
  exact not_not.mp (filter_eq_empty_iff.mp eq h)

theorem lower : Lower G.matrix S 3 := by
  refine ⟨(G.feasible_iff_independent S).mp initial, ?_⟩
  intro U gain
  rw [UMP.distance_card]
  by_contra! tooShort
  have ok := (alternatives _).mp ⟨tooShort.le,by rwa [symmDiff_symmDiff_cancel_left]⟩
  exact tooShort.ne (length_three _ ok)

theorem shortest (D : Labels) : UMP.Shortest G.matrix S (S ∆ D) ↔ D ∈ choices := by
  have dist (X : Labels) : UMP.distance S (S ∆ X) = X.card := by
    rw [UMP.distance_card,symmDiff_symmDiff_cancel_left]
  constructor
  · intro h
    have p : ({0,3,6} : Labels) ∈ choices := by decide
    have d := h.2 _ ((alternatives _).mpr p).2
    rw [dist,dist,length_three _ p] at d
    exact (alternatives D).mp ⟨d,h.1⟩
  intro p
  refine ⟨((alternatives D).mpr p).2,fun U gain => ?_⟩
  rw [dist,length_three _ p]
  exact lower.length U gain

theorem tight : Tight G.matrix S T 3 3 :=
  ⟨(G.feasible_iff_independent T).mp maximum.1,by decide,by decide⟩

/-- A gain of at least three at lower bound three needs these dimensions. -/
theorem minimum_size {n m : ℕ} {H : Instance (Fin n) (Fin m)} {J K : UMP.Selection m}
    (lb : Lower H.matrix J 3) (ok : H.Feasible K) (gain : J.card + 3 ≤ K.card) :
    13 ≤ n ∧ 9 ≤ m := by
  have independent := (H.feasible_iff_independent _).mp ok
  have d := lb.comparison independent
  rw [UMP.distance_card] at d
  have count := lb.deficit independent
  have occupied : (positions K).Nonempty :=
    card_pos.mp (by rw [card_positions]; omega)
  have size := (H.card_lt_touched occupied (H.independent_of_forest ok)).trans_le
    (card_le_univ _)
  have labels := card_le_univ (J ∆ K)
  rw [card_positions,Fintype.card_fin] at size
  rw [Fintype.card_fin] at labels
  omega

abbrev Family := Finset Labels

/-- Each member is individually a shortest augmentation from the same S. -/
def Packing (P : Family) : Prop :=
  P.card = 3 ∧ (∀ D ∈ P, UMP.Shortest G.matrix S (S ∆ D)) ∧
    ∀ D ∈ P, ∀ E ∈ P, D ≠ E → Disjoint D E

def triples : Finset Family := {
  {{0,3,6},{1,4,7},{2,5,8}},
  {{0,3,7},{1,4,6},{2,5,8}},
  {{0,3,7},{1,4,8},{2,5,6}}}

theorem enumeration (P : Family) : Packing P ↔ P ∈ triples := by
  have list : ((powersetCard 3 choices).filter fun P =>
      (P.offDiag.filter fun u => ¬ Disjoint u.1 u.2) = ∅) = triples := by decide +kernel
  rw [← list,mem_filter,mem_powersetCard,Packing]
  simp only [shortest,filter_eq_empty_iff,mem_offDiag,not_not]
  exact ⟨fun ⟨a,b,c⟩ => ⟨⟨fun _ h => b _ h,a⟩,fun _ h => c _ h.1 _ h.2.1 h.2.2⟩,
    fun ⟨⟨a,b⟩,c⟩ => ⟨b,fun _ h => a h,fun D h E k ne => @c (D,E) ⟨h,k,ne⟩⟩⟩

theorem number : choices.card = 7 ∧ triples.card = 3 := by decide

/-- All three exchanges together reach T, yet some two fail. -/
theorem obstruction {P : Family} (p : Packing P) :
    S ∆ P.biUnion id = T ∧
    ∃ D ∈ P, ∃ E ∈ P, D ≠ E ∧ ¬ G.Feasible (S ∆ (D ∪ E)) := by
  have cases := (enumeration _).mp p
  simp only [triples,mem_insert,mem_singleton] at cases
  rcases cases with rfl|rfl|rfl
  · refine ⟨by decide,{0,3,6},by decide,{1,4,7},by decide,by decide,?_⟩
    rw [← valid_iff]
    decide +kernel
  · refine ⟨by decide,{0,3,7},by decide,{1,4,6},by decide,by decide,?_⟩
    rw [← valid_iff]
    decide +kernel
  · refine ⟨by decide,{1,4,8},by decide,{2,5,6},by decide,by decide,?_⟩
    rw [← valid_iff]
    decide +kernel

/-- The descending pass already solves the 13-vertex instance. Adding two
isolates makes its test miss. Compression drops both, so the next greedy
pass actually starts the distance-three phase at S. -/
theorem starting_point :
    (Screen.front.eval (13,data)).1 = (((13,data),mask T),true) ∧
    (Screen.front.eval (15,data)).1 = (((15,data),mask T),false) ∧
    (Reduction.ArrayCode.compress (15,data)).1.2 = (13,data) ∧
    (Greedy.run (13,data)).1 = mask S := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

/-- This is an example for the distance lemma. The actual batch cap
at this size is one, so no three simultaneous choices are asserted. -/
theorem quota : Capped.third 13 3 ∧ Capped.cap 13 1 = 1 := by decide +kernel

#print axioms shortest
#print axioms tight
#print axioms enumeration
#print axioms obstruction
#print axioms minimum_size
#print axioms starting_point
#print axioms quota

end GMP.Simultaneous
