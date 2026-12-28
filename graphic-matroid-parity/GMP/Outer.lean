import GMP.Outer.Walk
import GMP.Outer.Terminal

/-!
# Composition theorem for the checked scalar outer program

The program `solver p` consumes the original graph and returns its Boolean
selection mask. The theorem `solves` reduces its full specification to
the three local laws on the checked subroutines in `p`. It supplies the
preprocessing, greedy initialization, policy arithmetic, every loop and
restart, the fresh-probe rule, the terminal route, and the lift.

The local table and search implementation laws remain explicit inputs
to this composition theorem. They are about measurements of those
subroutines, not budgets provided to the running program.
-/

namespace GMP.Outer

open GMP.Driver GMP.Cost UMP

variable {n m c : ℕ} {C : ℝ} {G : Instance (Fin n) (Fin m)} {p : Backend}

def setup (G : Instance (Fin n) (Fin m)) :=
  (Greedy.run (GMP.encode G)).2 + (count n).2 + 9

theorem setup_bound (G : Instance (Fin n) (Fin m))
    (hn : 0 < n) (hm : 0 < m) (size : n ≤ 4*m) :
    (setup G : ℝ) ≤ 215 * Time.core n m := by
  have greedy := Greedy.reduced_bound G hn size
  have bits : ((count n).2 : ℝ) ≤ 16+13*Time.W n := by
    unfold Time.W
    exact_mod_cast (count_spec n).2
  have hw := Time.W_one hn
  have mw : Time.W n ≤ (m:ℝ)*Time.W n :=
    le_mul_of_one_le_left (Time.W_nonneg _) (by exact_mod_cast hm)
  have core : (m:ℝ)*Time.W n ≤ Time.core n m :=
    le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) (Time.W_nonneg _)) (Time.sqrt_one hn)
  unfold setup
  push_cast
  linarith only [greedy,bits,hw,mw,core]

/-- A replay and a cost ledger are extracted from the very same checked
execution. In particular the final failed search occurs in its ledger.
No operation count is existentially estimated in the equality. -/
theorem Laws.tally (h : Laws p G c C) :
    let z := (reduced p).run (GMP.encode G)
    ∃ report : Report m,
    ∃ history : Replay G.matrix (Policy.K n) (Policy.cap n) (Greedy.seed G) report,
    ∃ prices : Time.Contracts history.trace m c (factor C),
      z.1 = GMP.mask report.answer ∧ z.2 = setup G + prices.measured := by
  obtain ⟨xs,t,work,layers,len,boundary,time,extend⟩ := h.short (Greedy.lower G)
  obtain ⟨ts,u,tail,last,route,ans,terms,paid,price⟩ :=
    h.terminal (long_of_layers layers len)
  let report : Report m := ⟨xs,t,ts,u⟩
  have history : Replay G.matrix (Policy.K n) (Policy.cap n) (Greedy.seed G) report :=
    ⟨layers,len,route⟩
  have ledger : Priced n m c (factor C) report.events (work+tail) :=
    extend _ _ paid
  obtain ⟨charges,eq⟩ := ledger.measured history h.vertices price
  refine ⟨report,history,charges,?_⟩
  have beginBoard : (Greedy.routine.run (GMP.encode G)).1 = board G (Greedy.seed G) :=
    (Greedy.routine_spec G).1
  have beginCost : (Greedy.routine.run (GMP.encode G)).2 = (Greedy.run (GMP.encode G)).2 := rfl
  simp only [reduced,reduceRun,Cost.bind,beginBoard,boundary,ans,ret,beginCost,time,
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
  obtain ⟨D,nonnegative,total⟩ := Time.reduced_bound c
  have hc := factor_nonneg h.1
  refine ⟨215 + D * factor C,by positivity,?_⟩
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

end GMP.Outer
