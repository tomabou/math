import SEDC.Algorithm
import SEDC.GraphAlgorithm
import SEDC.GraphSequence

/-!
# Shortest even simple directed cycle

A fixed deterministic high-level program accepts the order of a
directed graph and its Boolean adjacency matrix. It outputs the Boolean
matrix of a shortest even simple directed cycle, or the empty matrix
when no such cycle exists.

The run is a single rational-arithmetic event trace. The theorem bounds
its length and the bit lengths of all numerical operands and results.
-/

namespace SEDC

open Cost (Prog)
open Cost.Trace
open WeightedEdmonds (scalarBits)

/-- Uniform existence, correctness, operation count and intermediate
bit length in the unit-cost arithmetic and comparison model. -/
theorem shortest_even_directed_cycle :
    ∃ (p : Prog) (c : ℕ), ∀ (n : ℕ) (G : Graph n),
      let run := execute p (graphInput (K := ℚ) G)
      ∃ H : Graph n,
        run.out = graphVal H ∧ Solves G H ∧
        (run.out = graphVal (emptyGraph n) ↔ ¬∃ l, CycleList G l) ∧
        run.events.length ≤ (n+2)^c ∧ run.Safe ∧
        (∀ J : ℚ → ℕ, run.out = (p.run J (graphInput G)).out ∧
          run.events.length = (p.run J (graphInput G)).time) ∧
        (n+2)^c ≤ (graphInputBits n + 2)^c ∧
        scalarBits run.out ≤ (n+2)^c ∧
        ∀ e ∈ run.events, scalarBits e.arg ≤ (n+2)^c ∧ scalarBits e.result ≤ (n+2)^c := by
  letI : ∀ i, CharP (binarySpec.k i) 2 := fun _ =>
    inferInstanceAs (CharP (RatFunc (ZMod 2)) 2)
  obtain ⟨_, h⟩ := wide_length binarySpec
  obtain ⟨p, a, b, hp⟩ := graph_program (S := binarySpec) () h.all
  refine ⟨BinarySimulation.compile p, max a b + 2, ?_⟩
  intro n G
  obtain ⟨ho, ht, hw⟩ := hp n G
  obtain ⟨hres, htime, hval, hfit⟩ :=
    BinarySimulation.compile_graph (p := p) (G := G) (L := recover shortestLength G) ho ht hw
  have hs := recover_solves G
  refine ⟨recover shortestLength G, hres, hs, ?_, htime, execute_safe _ _,
    fun J => ⟨(exact_run J _ _).1, (exact_run J _ _).2.1⟩,
    Nat.pow_le_pow_left (Nat.add_le_add_right (dimension_le_graphInputBits n) 2) _,
    hval, hfit⟩
  rw [hres, (graphVal_injective ℚ n).eq_iff, hs.empty_iff]
  apply not_congr
  constructor
  · rintro ⟨σ,hσ⟩
    obtain ⟨l,hl,_⟩ := (exists_cycleList_iff G _).mpr ⟨σ,hσ,rfl⟩
    exact ⟨l,hl⟩
  · rintro ⟨l,hl⟩
    obtain ⟨σ,hσ,_⟩ := (exists_cycleList_iff G _).mp ⟨l,hl,rfl⟩
    exact ⟨σ,hσ⟩

end SEDC

#print axioms SEDC.shortest_even_directed_cycle
