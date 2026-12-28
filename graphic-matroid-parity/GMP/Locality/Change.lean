import GMP.Solver.Endpoints

/-!
# Every endpoint can matter, even in a forest

When all labels are simultaneously feasible, the unique maximum is
the full set. At any given endpoint we can change just that endpoint
to make its edge a loop. This destroys feasibility of the full set.
The argument concerns the problem itself and imposes no syntax on
the map returning an answer.
-/

namespace GMP.Execution.Locality

open Finset Instance Endpoints
open GMP.Reduction.ArrayCode (load)

variable {n m : ℕ}

private theorem no_loop (G : Instance (Fin n) (Fin m)) {J : Finset (Fin m)}
    (forest : G.Feasible J) (e : Fin m × Bool) (selected : e.1 ∈ J) : (G.edge e).1 ≠ (G.edge e).2 := by
  intro loop
  have mem : e ∈ positions J := by simp [positions,selected]
  obtain ⟨v,h⟩ := forest {e} (singleton_subset_iff.mpr mem) (singleton_nonempty _)
  simp only [degree,sum_singleton,endsAt,loop] at h
  split at h <;> omega

theorem make_loop_of_mem {a : Array ℕ} (ok : Valid n m a) (i : ℕ) (hi : i < 4*m)
    {J : Finset (Fin m)} (selected : (⟨i/4,by omega⟩ : Fin m) ∈ J) :
    ∃ b : Array ℕ, ∃ good : Valid n m b,
      (∀ j, j ≠ i → a[j]? = b[j]?) ∧ ¬(graph good).Feasible J := by
  let j := 2*(i/2)
  let partner := if i = j then j+1 else j
  have adjacent : i = j ∨ i = j+1 := by dsimp [j]; omega
  have inside : partner < 4*m := by unfold partner j; split <;> omega
  have bound : i < a.size := hi.trans_eq ok.1.symm
  let b := a.set i (load a partner) bound
  have atCell (k : ℕ) : load b k = if i = k then load a partner else load a k := by
    simp only [b,load,Array.getElem?_set]
    split <;> rfl
  have good : Valid n m b := by
    refine ⟨by simp [b,ok.1],?_⟩
    intro k
    rw [atCell]
    split
    · exact ok.2 ⟨partner,inside⟩
    exact ok.2 k
  refine ⟨b,good,fun k ne => (Array.getElem?_set_ne bound ne.symm).symm,?_⟩
  have equal : load b j = load b (j+1) := by
    rw [atCell,atCell]
    unfold partner
    rcases adjacent with h | h <;> simp only [h] <;> simp
  intro forest
  let p : Fin m := ⟨i/4,by omega⟩
  by_cases first : j = 4*p.val
  · apply no_loop _ forest (p,false) selected
    apply Fin.ext
    change load b (4*p.val) = load b (4*p.val+1)
    rw [← first]
    exact equal
  have second : j = 4*p.val+2 := by dsimp [p,j] at first ⊢; omega
  apply no_loop _ forest (p,true) selected
  apply Fin.ext
  change load b (4*p.val+2) = load b (4*p.val+3)
  rw [show 4*p.val+3 = 4*p.val+2+1 by omega,← second]
  exact equal

theorem make_loop {a : Array ℕ} (ok : Valid n m a) (i : ℕ) (hi : i < 4*m) :
    ∃ b : Array ℕ, ∃ good : Valid n m b,
      (∀ j, j ≠ i → a[j]? = b[j]?) ∧ ¬(graph good).Feasible univ :=
  make_loop_of_mem ok i hi (mem_univ _)

theorem necessary (f : GMP.Input → Array Bool)
    (correct : ∀ H : Instance (Fin n) (Fin m),
      H.Maximum (GMP.decode m (f (GMP.encode H))))
    (G : Instance (Fin n) (Fin m)) (forest : G.Feasible univ)
    (i : ℕ) (hi : i < 4*m) :
    ∃ b : Array ℕ, Valid n m b ∧
      (∀ j, j ≠ i → (GMP.encode G).2[j]? = b[j]?) ∧ f (GMP.encode G) ≠ f (n,b) := by
  obtain ⟨b,hb,same,broken⟩ := make_loop (encode_valid G) i hi
  refine ⟨b,hb,same,?_⟩
  intro out
  have full : GMP.decode m (f (GMP.encode G)) = univ :=
    eq_of_subset_of_card_le (subset_univ _) ((correct G).2 univ forest)
  have safe := (correct (graph hb)).1
  rw [roundtrip hb,← out,full] at safe
  exact broken safe

end GMP.Execution.Locality
