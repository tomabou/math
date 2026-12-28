import GMP.SpanCheck.Front
import GMP.Screen.Dispatch

/-!
# Predicting successful probes without unfolding the evaluator

A short parent map supplies a span certificate in an example. The two
order lemmas then identify the answer by a prefix or by the previously
observed result of the decreasing scan. None of these witnesses are
inputs to the program.
-/

namespace GMP.SpanCheck

open Greedy Instance

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {J : Finset (Fin m)}

/-- Each step is the identity or follows one selected occurrence in
either orientation. It suffices to reach common endpoints after d steps. -/
theorem spans_of_parent (p : Fin n → Fin n) (d : ℕ)
    (path : ∀ x, x = p x ∨ ∃ e : Fin m × Bool, e.1 ∈ J ∧
      (G.edge e = (x,p x) ∨ G.edge e = (p x,x)))
    (common : ∀ e, p^[d] (G.edge e).1 = p^[d] (G.edge e).2) :
    Spans G J := by
  have one (x) : diff x (p x) ∈ space G (positions J) := by
    rcases path x with eq | ⟨e,mem,h⟩
    · rw [← eq]
      simp [diff]
    have col : G.incidence e ∈ space G (positions J) :=
      Submodule.subset_span ⟨e,mem_positions.mpr mem,rfl⟩
    rw [incidence_diff] at col
    rcases h with left | right
    · rw [left] at col
      exact col
    rw [right] at col
    rw [← diff_reverse]
    exact (space G (positions J)).neg_mem col
  have reach (k : ℕ) (x) : diff x (p^[k] x) ∈ space G (positions J) := by
    induction k with
    | zero => simp [diff]
    | succ k ih =>
      rw [Function.iterate_succ_apply',← diff_add x (p^[k] x)]
      exact (space G (positions J)).add_mem ih (one _)
  intro e
  have l := reach d (G.edge e).1
  have r := (space G (positions J)).neg_mem (reach d (G.edge e).2)
  rw [common e] at l
  rw [diff_reverse] at r
  rw [incidence_diff,← diff_add _ (p^[d] (G.edge e).2)]
  exact (space G (positions J)).add_mem l r

private theorem hit (up : Bool)
    (bits : (Screen.run (select up) (GMP.encode G)).1.2.2 = GMP.mask J)
    (spans : Spans G J) :
    ((front up).eval (GMP.encode G)).1 = ((GMP.encode G,GMP.mask J),true) := by
  obtain ⟨value,test,_⟩ := front_result up G
  rw [bits] at value
  rw [bits,decode_mask] at test
  exact Prod.ext value (test.mpr spans)

/-- Reuse the mask of the first screen even if its size test failed. -/
theorem hit_descending
    (bits : (Screen.front.eval (GMP.encode G)).1.1.2 = GMP.mask J)
    (spans : Spans G J) :
    ((front false).eval (GMP.encode G)).1 = ((GMP.encode G,GMP.mask J),true) := by
  refine hit false ?_ spans
  obtain ⟨T,_,out,_⟩ := Screen.scan_spec G
  obtain ⟨checked,_⟩ := Screen.check_run (GMP.encode G) T
  have keep : (Screen.front.eval (GMP.encode G)).1.1 = (Screen.run Screen.scan (GMP.encode G)).1 := by
    change (Screen.run Screen.front (GMP.encode G)).1.1 = _
    simp only [Screen.front,Screen.run_pipe,Cost.bind,out,checked]
  rw [keep,descending_scan] at bits
  exact bits

theorem prefix_result (k : ℕ) (first : ∀ i : Fin m, i ∈ J ↔ i.val < k)
    (h : G.Maximum J) : Greedy.seed G = J := by
  have through (i : ℕ) (hi : i ≤ m) :
      Greedy.through G i = J.filter (fun p => p.val < i) := by
    induction i with
    | zero =>
      change ∅ = _
      simp
    | succ i ih =>
      let p : Fin m := ⟨i,hi⟩
      rw [through_step G hi,ih (by omega),Greedy.next]
      have test (S : Finset (Fin m)) :
          Driver.Serial.test G.matrix S = true ↔ G.Feasible S :=
        (Driver.Serial.test_iff _ _).trans (G.feasible_iff_independent _).symm
      by_cases early : i < k
      · have yes := G.feasible_subset h.1 (Finset.insert_subset ((first p).mpr early)
          (Finset.filter_subset (fun j => j.val < i) J))
        rw [ite_eq_left ((test _).mpr yes)]
        ext j
        simp only [Finset.mem_insert,Finset.mem_filter,first,Fin.ext_iff]
        omega
      have all : J.filter (fun j => j.val < i) = J :=
        Finset.filter_true_of_mem (fun j hj => ((first j).mp hj).trans_le (by omega))
      have still : J.filter (fun j => j.val < i+1) = J :=
        Finset.filter_true_of_mem (fun j hj => ((first j).mp hj).trans_le (by omega))
      have no : ¬ G.Feasible (insert p J) := by
        intro added
        have bad := h.2 _ added
        rw [Finset.card_insert_of_notMem (mt (first p).mp early)] at bad
        omega
      rw [all,still,ite_eq_right (mt (test _).mp no)]
  rw [← through_end,through _ le_rfl]
  exact Finset.filter_true_of_mem (fun i _ => i.isLt)

/-- An initial block forming a spanning forest is the entire answer in
increasing order. -/
theorem hit_ascending (k : ℕ) (first : ∀ i : Fin m, i ∈ J ↔ i.val < k)
    (ok : G.Feasible J) (spans : Spans G J) :
    ((front true).eval (GMP.encode G)).1 = ((GMP.encode G,GMP.mask J),true) := by
  refine hit true ?_ spans
  have size : Reduction.ArrayCode.numPairs (GMP.encode G).2 = (m,3) :=
    Reduction.ArrayCode.numPairs_encode G
  have bits := (Greedy.scan_spec G).1.1
  rw [prefix_result k first (optimum ok spans)] at bits
  simp only [select,ite_true,Screen.run_bind,Screen.pairs_run,
    size,Cost.bind,ascending_run,Reduction.ArrayCode.keep,bits]

end GMP.SpanCheck
