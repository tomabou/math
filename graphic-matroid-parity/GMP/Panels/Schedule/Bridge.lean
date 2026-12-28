import GMP.Panels.Schedule.Shelf
import GMP.Time.Search.Interface
import GMP.Capped

/-!
# From the concrete sparse search and the five sweeps to the capped solver

The freeze call precedes the table at radius k.  A zero radius is
settled by the greedy seed, and lengths beyond the square-root cut use
the terminal search method.  The same checked backend handles all
three cases under the outer loop.
-/

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Outer GMP.Search.Schedule

variable {n m k c : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {p : Programs} {q : Methods}

def backend (p : Programs) (q : Methods) : Backend :=
  ⟨table p q.freeze,q.probe,q.next⟩

theorem ready_table (nn : 0 ≤ C) (method : Search.Schedule.Correct q n m G C)
    (ok : Ready p G c K) (size : Compact n m)
    (brief : Short n k) (low : Lower G.matrix s (Driver.dist k)) :
    Passed p q.freeze G s k c (C+K+50) := by
  have sh : Budget.Shape n m k := ⟨size.npos,size.mpos,size.reduced,size.finite,brief.2⟩
  obtain ⟨kept,price,t,done,snap,line,named⟩ := method.freeze k s low
  obtain ⟨h,eq⟩ := retain snap done
  have run : Change.Lineage G.matrix s t h.code := by
    rw [eq]
    exact line
  have call := ok sh brief.1 low h run named
  exact supplied nn sh (Prod.ext kept rfl) price call

private theorem adjust_cost {x ℓ : ℕ} (size : Compact n m) (pos : 0 ≤ K)
    (paid : (x:ℝ) ≤ C*Time.search n m ℓ) :
    (x:ℝ) ≤ (C+K+50)*Time.search n m ℓ :=
  paid.trans (mul_le_mul_of_nonneg_right (by linarith)
    (zero_le_one.trans (Outer.one_search size.npos size.mpos _)))

theorem laws (nn : 0 ≤ C) (pos : 0 ≤ K)
    (method : Search.Schedule.Correct q n m G C)
    (ok : Ready p G c K) (size : Compact n m) :
    Capped.Laws (backend p q) G c (C+K+50) where
  vertices := size.npos
  labels := size.mpos
  nonnegative := by positivity
  table _ _ brief low := ready_table nn method ok size brief low
  probe k s brief low := by
    obtain ⟨board,result,cost⟩ := method.probe k s brief low
    exact ⟨board,result,adjust_cost size pos cost⟩
  next s low := by
    obtain ⟨r,out,board,cost⟩ := method.next s low.feasible
    exact ⟨r,out,board,adjust_cost size pos cost⟩

def Available (q : Methods) (C : ℝ) :=
  ∀ {n m : ℕ}, Compact n m → ∀ G : Instance (Fin n) (Fin m), Search.Schedule.Correct q n m G C

theorem implementation (nn : 0 ≤ C) (pos : 0 ≤ K)
    (method : Available q C) (ok : Uniform p c K) :
    Capped.Implements (backend p q) c (C+K+50) := by
  refine ⟨by positivity,?_⟩
  intro n m hn hm dense simple G
  have sh : Compact n m := ⟨hn,hm,dense,simple⟩
  exact laws nn pos (method sh G) (ok G) sh

theorem solver_of_clients (nn : 0 ≤ C) (method : Available q C)
    (sh : Conditional .short) (pa : Conditional .pair) (th : Conditional .third)
    (pl : Conditional .plain) (pk : Conditional .packed) :
    ∃ p : Programs, GMP.Solves (Capped.solver (backend p q)) := by
  obtain ⟨p,_,_,pos,ok⟩ := assemble sh pa th pl pk
  exact ⟨p,Capped.solves (implementation nn pos method ok)⟩

end GMP.Panels.Shelf
