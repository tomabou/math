import SEDC.GraphCost
import SEDC.GraphSimulation
import WeightedEdmonds.Model.BitLengths
import WeightedEdmonds.Model.Realization

/-!
# From a uniform wide length routine to a bit-bounded program

Use a single environment containing every finite Boolean adjacency matrix.
The input contains the dimension and the matrix. The output alone records
the surviving arcs. The source machine uses one binary coefficient field
and realizes its working field of rational functions by the construction
in WeightedEdmonds. The compiled machine runs over the rationals.

The compiler proof measures both the number of events and the bit
lengths of their arguments and results on one chronological trace.
-/

noncomputable section
set_option autoImplicit false

namespace SEDC
open Cost (Val Prog nb)
open Cost.Trace
open UCost
open WeightedEdmonds (scalarBits rationalBits)

def graphInput {K : Type} {n : ℕ} (G : Graph n) : Val K :=
  .pair (.nat n) (graphVal G)

/-- Binary dimension followed by the n² adjacency bits. -/
def graphInputBits (n : ℕ) := nb n + n * n

theorem dimension_le_graphInputBits (n : ℕ) : n ≤ graphInputBits n := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    have h : n+1 ≤ (n+1) * (n+1) := by rw [Nat.mul_succ]; exact Nat.le_add_left _ _
    exact h.trans (Nat.le_add_left _ _)

theorem graphInput_height {K : Type} (H : K → ℕ) {n : ℕ} (G : Graph n) :
    (graphInput G).height H ≤ n + 2 :=
  max_le ((nb_le n).trans (Nat.le_succ _)) (graphVal_height H G)

/-- This family has no promise on the graph or its dimension. -/
def graphEnv (S : Spec) (i : S.I) : Env S (fun _ : Σ n, Graph n => i) where
  size := Sigma.fst
  bits := Sigma.fst
  le _ := le_rfl
  data x := graphInput x.2
  fiber _ _ _ := rfl
  fit := ⟨1, fun x => by rw [pow_one]; exact graphInput_height _ _⟩

theorem graph_program {S : Spec} (i : S.I) (h : LengthCost S) :
    ∃ (p : Prog) (a b : ℕ), ∀ (n : ℕ) (G : Graph n),
      let r := p.run (S.H i) (graphInput G)
      r.out = graphVal (recover shortestLength G) ∧
      r.time ≤ (n + 2)^a ∧ r.peak ≤ (n + 2)^b := by
  have hn : N (graphEnv S i) Sigma.fst :=
    ⟨(P.input (graphEnv S i)).fst, Small.self _⟩
  have hG : P (graphEnv S i) (fun x => graphVal x.2) := (P.input (graphEnv S i)).snd
  obtain ⟨p, ho, ⟨a, ht⟩, ⟨b, hw⟩⟩ := cost_of_length h (fun x => x.2) hn hG
  exact ⟨p, a, b, fun n G => ⟨ho ⟨n,G⟩, ht ⟨n,G⟩, hw ⟨n,G⟩⟩⟩

namespace BinarySimulation

theorem smallScalars : SmallScalars rationalBits := by
  constructor <;> decide

private theorem triple_le_pow {a b : ℕ} (n : ℕ) (h : a ≤ b) :
    3 * (n+2)^a ≤ (n+2)^(b+2) := by
  rw [pow_add, Nat.mul_comm]
  have h3 : 3 ≤ (n+2)^2 :=
    (show 3 ≤ 2^2 by decide).trans (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) h) h3

/-- Graph inputs and outputs contain no field elements, so
`encode` preserves their entries by definition. -/
theorem compile_graph {p : Prog} {a b n : ℕ} {G L : Graph n}
    (ho : (p.run (fun _ : F₂ => 0) (graphInput G)).out = graphVal L)
    (ht : (p.run (fun _ : F₂ => 0) (graphInput G)).time ≤ (n+2)^a)
    (hw : (p.run (fun _ : F₂ => 0) (graphInput G)).peak ≤ (n+2)^b) :
    let run := execute (compile p) (graphInput (K := ℚ) G)
    let bound := (n+2)^(max a b + 2)
    run.out = graphVal L ∧ run.events.length ≤ bound ∧
      scalarBits run.out ≤ bound ∧ ∀ e ∈ run.events,
        scalarBits e.arg ≤ bound ∧ scalarBits e.result ≤ bound := by
  have hs := compile_simulates smallScalars p (graphInput G)
  let bound := (n+2)^(max a b + 2)
  have h3 : 3 ≤ bound := by
    simpa only [pow_zero, mul_one] using
      (triple_le_pow n (Nat.zero_le (max a b)))
  have hn : n+2 ≤ bound := Nat.le_self_pow (by omega) _
  have hb : Base rationalBits bound :=
    ⟨(show 2 ≤ 3 by decide).trans h3, smallScalars.zero.trans h3⟩
  have hpeak : ((compile p).run rationalBits (graphInput G)).peak ≤ bound :=
    hs.peak.trans (max_le h3
      (hw.trans (Nat.pow_le_pow_right (by omega)
        ((le_max_right a b).trans (Nat.le_add_right _ 2)))))
  have hr := aligned hb (compile p) (graphInput G) ((graphInput_height _ _).trans hn) hpeak
  refine ⟨hr.out.trans (hs.out.trans ?_), hr.time.le.trans (hs.time.trans ?_), hr.value, ?_⟩
  · exact congrArg encode ho
  · exact (Nat.mul_le_mul_left 3 ht).trans (triple_le_pow n (le_max_left a b))
  · intro e he
    exact max_le_iff.mp (hr.fits e he)

end BinarySimulation

/-- Physical coefficients are bits. The working field is RatFunc (ZMod 2). -/
abbrev binarySpec : Spec := UCost.RCost.Physical.fieldSpec (fun _ : Unit => ZMod 2)

end SEDC
end
