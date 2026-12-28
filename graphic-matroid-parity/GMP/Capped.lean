import GMP.Capped.Ledger
import GMP.Capped.Phase
import GMP.Capped.Terminal
import GMP.Outer

/-!
# The checked outer program with the clipped J3 cap

The same operational outer loop runs the wrapped backend. Every
J3 invocation gets the minimum of the old quota and floor(n/ℓ²).
The witness selection and the charge are obtained from one run.
-/

namespace GMP.Capped

open GMP.Driver GMP.Cost UMP
open GMP.Outer (Backend board factor factor_nonneg Priced setup setup_bound count)

variable {n m c : ℕ} {C : ℝ} {G : Instance (Fin n) (Fin m)} {p : Backend}

def reduced (p : Backend) := Outer.reduced (wrap p)
def solver (p : Backend) := Outer.solver (wrap p)

/-- A replay and a cost ledger are extracted from the very same checked
execution. In particular the final failed search occurs in its ledger.
No operation count is existentially estimated in the equality. -/
theorem Laws.tally (h : Laws p G c C) :
    let z := (reduced p).run (GMP.encode G)
    ∃ report : Report m,
    ∃ history : Replay G.matrix (Policy.K n) (Capped.cap n) (Greedy.seed G) report,
    ∃ prices : Prices history.trace m c (factor (C+9)),
      z.1 = GMP.mask report.answer ∧ z.2 = setup G + prices.measured := by
  obtain ⟨xs,t,work,layers,len,boundary,time,extend⟩ := h.short (Greedy.lower G)
  obtain ⟨ts,u,tail,last,route,ans,terms,paid,price⟩ :=
    h.terminal (long_of_layers layers len)
  let report : Report m := ⟨xs,t,ts,u⟩
  have history : Replay G.matrix (Policy.K n) (Capped.cap n) (Greedy.seed G) report :=
    ⟨layers,len,route⟩
  have ledger : Priced n m c (factor (C+9)) report.events (work+tail) :=
    extend _ _ paid
  obtain ⟨charges,eq⟩ := measured ledger history h.vertices price
  refine ⟨report,history,charges,?_⟩
  have beginBoard : (Greedy.routine.run (GMP.encode G)).1 = board G (Greedy.seed G) :=
    (Greedy.routine_spec G).1
  have beginCost : (Greedy.routine.run (GMP.encode G)).2 = (Greedy.run (GMP.encode G)).2 := rfl
  have terminal : Outer.terminal (wrap p) = Outer.terminal p := rfl
  simp only [reduced,Outer.reduced,Outer.reduceRun,terminal,Cost.bind,beginBoard,boundary,ans,ret,beginCost,time,
    terms,setup,eq]
  exact ⟨rfl,by omega⟩

theorem Laws.maximum (h : Laws p G c C) :
    Reduction.ArrayCode.Correct G ((reduced p).run (GMP.encode G)) := by
  obtain ⟨report,history,_,mask,_⟩ := h.tally
  rw [Reduction.ArrayCode.Correct,mask,GMP.size_mask,GMP.decode_mask]
  exact ⟨rfl,(G.maximum_iff_optimal _).mpr history.optimal⟩

/-- Uniformity is over sizes and inputs. The same three programs are
used at every size and on every legal call. -/
def Implements (p : Backend) (c : ℕ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ n m, 0 < n → 0 < m → n ≤ 4*m → m ≤ n^4 →
    ∀ G : Instance (Fin n) (Fin m), Laws p G c C

theorem reduced_bound (h : Implements p c C) :
    ∃ B : ℝ, 0 ≤ B ∧ Reduction.ArrayCode.Reduced (reduced p) B := by
  obtain ⟨D,nonnegative,total⟩ := price_bound c
  have hc := factor_nonneg (add_nonneg h.1 (by norm_num : (0:ℝ) ≤ 9))
  refine ⟨215 + D * factor (C+9),by positivity,?_⟩
  intro n m hn hm size limit G
  have law := h.2 n m hn hm size limit G
  obtain ⟨_,_,prices,_,cost⟩ := law.tally
  refine ⟨law.maximum,?_⟩
  rw [cost,Nat.cast_add,add_mul]
  exact add_le_add (setup_bound G hn hm size) (total prices hc hn size)

theorem solves (h : Implements p c C) : GMP.Solves (solver p) := by
  obtain ⟨_,nonnegative,bound⟩ := reduced_bound h
  exact Reduction.ArrayCode.publicSolver_solves (reduced p) nonnegative bound

theorem target (h : Implements p c C) : GMP.Target := ⟨solver p,solves h⟩

end GMP.Capped
