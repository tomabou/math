import GMP.Distance
import GMP.Locality.Certify

/-! Feasibility in the tightness and certificate tests. -/
namespace Guide.Nine
open GMP.Execution.Locality.Joining Finset
set_option maxHeartbeats 1500000

def data : Array ℕ := #[0,1,0,2, 0,1,0,3, 0,1,0,4, 5,6,7,8]
def G := GMP.Endpoints.graph (by decide : GMP.Endpoints.Valid 9 4 data)
def edges := G.edge

theorem encoded : GMP.encode G = (9,data) := GMP.Endpoints.roundtrip _

def J : Finset (Fin 4) := {0,3}
def T : Finset (Fin 4) := {1,2,3}
def I := paired T ×ˢ (univ : Finset Bool)

private theorem pair_bad {S : Finset (Fin 4 × Bool)} (i j : Fin 4)
    (h : i ≠ j) (a : i ≠ 3) (b : j ≠ 3)
    (hi : (i,false) ∈ S) (hj : (j,false) ∈ S) : ¬ Forest edges S := by
  intro forest
  let B : Finset (Fin 4 × Bool) := {(i,false),(j,false)}
  obtain ⟨x,leaf⟩ := forest B (insert_subset hi (singleton_subset_iff.mpr hj)) (by simp [B])
  have first : ∀ k : Fin 4, k ≠ 3 → edges (k,false) = (0,1) := by decide
  rw [degree, show B = {(i,false),(j,false)} from rfl,
    sum_insert (by simp [h]), sum_singleton, first i a, first j b] at leaf
  omega

theorem optimal : G.Maximum J := by
  change Best edges J
  constructor
  · have priv : ∀ i ∈ paired J, ∃ x : Fin 9, hits (edges i) x = 1 ∧
        ∀ j ∈ paired J, j ≠ i → hits (edges j) x = 0 := by decide
    intro A sub ne
    obtain ⟨i,hi⟩ := ne
    obtain ⟨x,one,other⟩ := priv _ (sub hi)
    use x
    unfold degree
    rw [sum_eq_single_of_mem i hi (fun j hj n => other j (sub hj) n)]
    exact one
  · have pl : ∀ K : Finset (Fin 4), J.card < K.card →
        ∃ i ∈ K, ∃ j ∈ K, i ≠ j ∧ i ≠ 3 ∧ j ≠ 3 := by decide
    intro K forest
    by_contra! gt
    obtain ⟨i,hi,j,hj,h,a,b⟩ := pl K gt
    exact pair_bad i j h a b (mem_paired.mpr hi) (mem_paired.mpr hj) forest

/-- Even the starting lower bound holds since there is no gain at all. -/
theorem lower : GMP.Lower G.matrix J 3 := by
  have h := (G.maximum_iff_optimal J).mp optimal
  exact ⟨h.1, fun K gain => ((UMP.optimal_iff_no_gain h.1).mp h ⟨K,gain⟩).elim⟩

/-- The numerical clauses of tightness hold, so feasibility is decisive. -/
theorem tight_iff : GMP.Tight G.matrix J T 1 3 ↔ G.Feasible T :=
  ⟨fun h => (G.feasible_iff_independent T).mpr h.feasible,
    fun h => ⟨(G.feasible_iff_independent T).mp h, by decide, by decide⟩⟩

theorem counterexample :
    G.Maximum J ∧ GMP.Lower G.matrix J 3 ∧
    J.card = 2 ∧ T.card = J.card + 1 ∧ UMP.distance J T = 3 ∧ GMP.slack₂ 3 J T = 0 ∧
    ¬G.Feasible T ∧ ¬GMP.Tight G.matrix J T 1 3 ∧
    paired T ⊆ fixed I (paired T) ∧ 2*T.card + 3 = Fintype.card (Fin 9) ∧
    Blocks I edges T ∧ ¬Certifies I edges T := by
  have bad : ¬Forest edges (paired T) :=
    pair_bad 1 2 (by decide) (by decide) (by decide)
      (mem_paired.mpr (show (1 : Fin 4) ∈ T by decide))
      (mem_paired.mpr (show (2 : Fin 4) ∈ T by decide))
  refine ⟨optimal, lower, by decide, by decide, by decide, by decide, bad,
    fun h => bad (tight_iff.mp h), by decide, by decide, ?_, fun h => bad h.original.1⟩
  intro _ B size forest
  have all : B = univ := eq_univ_of_card B (by rw [size]; decide)
  subst B
  have sub : paired T ⊆ fixed I (paired (univ : Finset (Fin 4))) := by decide
  exact bad (forest.mono sub)

#print axioms counterexample
end Guide.Nine
