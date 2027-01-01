import FastLDMI.Blocking.Reference

/-!
Amortized count of unsuccessful references. At a fixed row, a rejected
edge has both column endpoints in the row support. Restriction to that
support is an induced sublist, counted at most twice. This also handles
parallel input edges and an empty active set.
-/

namespace FastLDMI.Blocking.Forest
open Sparse Root Finset

variable {X I W K : Type} [Field K] {A : I → Prop} {B : I → X → K}
    {L : List (Branch X W)} {S : List (Note X I W)}
    {R : Refs X I W} {i : I} {x : X} {e : Note X I W}

theorem live_conflict {y : X} (hy : live A B y) (nz : B i x ≠ 0)
    (m : ∀ j, A j → minor B i j x y = 0) : B i y ≠ 0 := by
  obtain ⟨j,hj,w⟩ := hy
  intro z
  exact mul_ne_zero nz w (by simpa [minor,cross,pairAt,z] using m j hj)

variable [DecidableEq K]

def rejected (B : I → X → K) (R : Refs X I W) (i : I) (x : X) :=
  misses (possible B i) (R x)

theorem rejected_incident (b : Labelled A B L S) (k : References A B S R)
    (nz : B i x ≠ 0) (he : e ∈ rejected B R i x) :
    (x = e.1.1 ∨ x = e.1.2) ∧ B i e.1.1 ≠ 0 ∧ B i e.1.2 ≠ 0 := by
  obtain ⟨c,w⟩ := (k.name _ _).mp ((misses_sub _ _).subset he)
  have miss := missed he
  have m := (possible_iff (b.basis e c) i).not.mp (Bool.eq_false_iff.mp miss)
  push Not at m
  rcases w with ⟨rfl,q⟩|⟨rfl,q⟩
  · exact ⟨.inl rfl,nz,live_conflict q nz m⟩
  exact ⟨.inr rfl,live_conflict q nz (fun j hj => by rw [minor_flip,m _ hj,neg_zero]),nz⟩

variable [DecidableEq X]

theorem rejected_sub (b : Labelled A B L S) (k : References A B S R)
    (s : Finset X) (w : ∀ x, x ∈ s ↔ B i x ≠ 0) (hx : x ∈ s) :
    (rejected B R i x).length ≤
      tally S (fun e => if (x = e.1.1 ∨ x = e.1.2) ∧ e.1.1 ∈ s ∧ e.1.2 ∈ s then 1 else 0) := by
  let p (e : Note X I W) :=
    decide ((x = e.1.1 ∨ x = e.1.2) ∧ e.1.1 ∈ s ∧ e.1.2 ∈ s)
  have sub : (rejected B R i x).Sublist S := (misses_sub _ _).trans (k.sub x)
  have eq : (rejected B R i x).filter p = rejected B R i x := by
    rw [List.filter_eq_self]
    intro e he
    obtain ⟨p,u,v⟩ := rejected_incident b k ((w _).mp hx) he
    exact decide_eq_true ⟨p,(w _).mpr u,(w _).mpr v⟩
  have d := sub.filter p
  rw [eq] at d
  rw [tally_bool]
  exact d.length_le

theorem incidence (S : List (Note X I W)) (p : Induced S) (s : Finset X) :
    ∑ x ∈ s, tally S (fun e =>
      if (x = e.1.1 ∨ x = e.1.2) ∧ e.1.1 ∈ s ∧ e.1.2 ∈ s then 1 else 0) ≤ 2*s.card := by
  rw [← tally_sum]
  let q (e : Note X I W) := e.1.1 ∈ s ∧ e.1.2 ∈ s
  haveI : DecidablePred q := fun _ => inferInstanceAs (Decidable (_ ∈ s ∧ _ ∈ s))
  have bound : tally S (fun e => if q e then 1 else 0) ≤ s.card := by
    rw [tally_bool]
    exact p _ List.filter_sublist s fun _ he => of_decide_eq_true (List.mem_filter.mp he).2
  apply le_trans _ (Nat.mul_le_mul_left 2 bound)
  rw [← tally_mul]
  apply tally_mono
  intro e he
  by_cases h : q e
  · rw [if_pos h,mul_one]
    have upper : ∑ x ∈ s, ((if x = e.1.1 then 1 else 0)+(if x = e.1.2 then 1 else 0)) ≤ 2 := by
      rw [sum_add_distrib,sum_ite_eq',sum_ite_eq']
      split_ifs <;> omega
    apply le_trans _ upper
    apply sum_le_sum
    intro j hj
    split_ifs <;> grind
  have bad : ¬(e.1.1 ∈ s ∧ e.1.2 ∈ s) := h
  rw [if_neg h,mul_zero]
  exact le_of_eq (sum_eq_zero fun _ _ => if_neg fun d => bad d.2)

theorem rejected_count (b : Labelled A B L S) (k : References A B S R)
    (p : Induced S) (T : List X) (unique : T.Nodup) (mem : ∀ x, x ∈ T ↔ B i x ≠ 0) :
    tally T (fun x => (rejected B R i x).length) ≤ 2*T.length := by
  have m (x : X) : x ∈ T.toFinset ↔ B i x ≠ 0 := List.mem_toFinset.trans (mem x)
  rw [tally,← List.sum_toFinset _ unique,← List.toFinset_card_of_nodup unique]
  exact (sum_le_sum (fun _ hx => rejected_sub b k T.toFinset m hx)).trans
    (incidence S p T.toFinset)

end FastLDMI.Blocking.Forest
