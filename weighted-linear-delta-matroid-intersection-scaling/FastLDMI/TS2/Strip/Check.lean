import FastLDMI.TS2.Strip.Fold

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Strip

open Pulse (ref read put tab cons roll fmul fadd fsub fneg bind_val bind_time ref_val ref_time
  roll_val roll_le tab_val tab_le test test_val test_time)
open Star (unitVec)
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t D E W : Finset V}
    {f g : V → K} {i j : V} {a b c d : K} {n k : ℕ}
variable {U : I → Finset V} {A : Bank I V K} {F : Lookup I V K}
    {L M : Work I V K} {X : Item I V K}


theorem solve_fold (z : Chain h B U s L t) (c : Clean h B s)
    (r : Table B A F) (a : Solved B U t A) (q : I) (w : Whole h (U q)) :
    Valid B (U q ∩ s) ((fold B F q (A q) L).val.value (A q)) := by
  induction L generalizing s with
  | nil =>
    rw [z.last]
    change Valid B _ ((Cache.base V K).val.value _)
    rw [Cache.base_val]
    exact a q
  | cons X L ih =>
    obtain ⟨v,x,rfl,m,y,l⟩ := z.step
    have u : Whole h v := by
      rw [← union_sdiff_cancel_left m.disjoint]
      exact c.whole.diff x.whole
    rw [fold_cons,carry_eq,inter_union_distrib_left]
    have d : Clean h B (U q ∩ X.1.zone ∪ U q ∩ v) := by
      rw [← inter_union_distrib_left]
      exact c.restrict inter_subset_right (w.meet c.whole)
    exact Cache.valid d (m.restrict inter_subset_right inter_subset_right)
      (w.meet x.whole) (w.meet u) (r.reads q _) (y q)
      (ih l (c.restrict subset_union_right u))

theorem size_fold (z : Chain h B U s L t) (F : Lookup I V K) (q : I) (x : Rope V K) :
    (fold B F q x L).val.data.length ≤ s.card - t.card := by
  induction L generalizing s with
  | nil => exact Nat.zero_le _
  | cons X L ih =>
    obtain ⟨v,_,rfl,m,y,l⟩ := z.step
    rw [fold_cons,carry_eq,Cache.next_len,card_union_of_disjoint m.disjoint]
    have d := ih l
    have e := y.len q
    have b := card_le_card l.march.sub
    omega

theorem time_fold (z : Chain h B U s L t) (r : Table B A F) (q : I) :
    (fold B F q (A q) L).time ≤ 3+L.length*(255+120*(s.card-t.card)) := by
  induction L generalizing s with
  | nil => rw [List.length_nil,Nat.zero_mul,Nat.add_zero]; exact Nat.le_refl 3
  | cons X L ih =>
    obtain ⟨v,_,rfl,m,y,l⟩ := z.step
    rw [fold_step,card_union_of_disjoint m.disjoint,List.length_cons,Nat.succ_mul]
    have e := y.len q
    have b := card_le_card l.march.sub
    have j := carry_time r q X (fold B F q (A q) L).val
    have d := size_fold l F q (A q)
    have i := (ih l).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left L.length
        (show 255+120*(v.card-t.card) ≤ 255+120*(X.1.zone.card+v.card-t.card) by omega)) 3)
    omega

end Strip

end
end FastLDMI.TS2
