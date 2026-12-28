import Tests.QuotaRaw
import Tests.QuotaPrefix

/-!
# A complete branch of the unrestricted solver

The initial screen does not return. The reduced driver really enters
the third regime, performs the six calls with the adjusted caps, and
restores the optimum to the original labels. The record trace is exact.
Its scalar expansion counts the fields accessed by each instruction.
-/

namespace GMP.FourStars

open GMP.Execution GMP.Outer

/-- The very same code, including the initial scan, works at every size. -/
def Uniform (q : GraphicCode) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n m (H : Instance (Fin n) (Fin m)),
    ∃! z, (Screen.compile q).Executes (GMP.encode H) z ∧ Meets C H (erase z)

/-- Choosing a code tree which realizes the proved backend preserves
both its result and its count before the expansion of record fields. -/
theorem realize {p : Backend} (solves : GMP.Solves (Capped.solver p)) :
    ∃ q : GraphicCode, Uniform q ∧
      ∀ x, erase (q.base.eval x) = (Capped.solver p).run x := by
  obtain ⟨r,same⟩ := Execution.traces (Capped.solver p)
  obtain ⟨q,rfl⟩ := Execution.Code.realize r
  obtain ⟨C,nn,valid⟩ := (solves_iff _).mp solves
  obtain ⟨K,_,check⟩ := q.scalar_spec
  have pos : 0 ≤ K*C := mul_nonneg (Nat.cast_nonneg _) nn
  refine ⟨q,⟨Screen.factor+K*C,add_nonneg Screen.factor_nonneg pos,?_⟩,same⟩
  intro n m H
  have law := valid n m H
  rw [← same] at law
  obtain ⟨out,_,upper⟩ := check (GMP.encode H)
  have expanded : Meets (K*C) H (erase (q.eval (GMP.encode H))) := by
    refine ⟨?_,?_,?_⟩
    · simp only [erase,out]; exact law.1
    · simp only [erase,out]; exact law.2.1
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left law.2.2 (Nat.cast_nonneg _))
    change ((q.eval (GMP.encode H)).2.length : ℝ) ≤
      K * ((q.base.eval (GMP.encode H)).2.length : ℝ)
    exact_mod_cast upper
  simp only [Code.executes_iff]
  exact ⟨_,⟨rfl,Screen.benefit H pos q expanded⟩,fun _ h => h.1.symm⟩

/-- The reverse scan costs 3094 scalar events including the handoff.
The remainder has the complete fixed-record account on the original
input, with exactly the same answer after expansion into scalar events. -/
def StrictCase (p : Backend) (q : GraphicCode) (width : ℕ) :=
  let x : GMP.Input := (31,data)
  let a := (Screen.front.eval x).2 ++ [.assign,.guard]
  let z := q.eval x
  ∃ I J K : Labels, CallPath p I J K ∧
    let cost := originalCharge p I J K
    erase (q.base.eval x) = (GMP.mask (stage 4),cost) ∧
    (Screen.compile q).Executes x (GMP.mask (stage 4),a ++ z.2) ∧
    a.length = 3094 ∧ cost ≤ z.2.length ∧ z.2.length ≤ width*cost

/-- A single all-input program and a single expansion width.
The charges on this concrete input are projections of that program. -/
theorem complete :
    ∃ (p : Backend) (q : GraphicCode) (w : ℕ), 0 < w ∧
      GMP.Solves (Capped.solver p) ∧ Installed p ∧ Uniform q ∧
      (∀ x, erase (q.base.eval x) = (Capped.solver p).run x ∧
        (q.eval x).2.length ≤ w*(q.base.eval x).2.length) ∧ StrictCase p q w := by
  obtain ⟨p,solved,method,run⟩ := full_run
  obtain ⟨I,J,K,path,price⟩ := original solved run
  obtain ⟨q,all,same⟩ := realize solved
  obtain ⟨w,pos,law⟩ := q.scalar_spec
  have base := (same (31,data)).trans price
  obtain ⟨result,lo,hi⟩ := law (31,data)
  have sz : (q.base.eval (31,data)).2.length = originalCharge p I J K :=
    congrArg Prod.snd base
  have ans : (q.eval (31,data)).1 = GMP.mask (stage 4) :=
    result.trans (congrArg Prod.fst base)
  rw [sz] at lo hi
  refine ⟨p,q,w,pos,solved,method,all,fun x => ⟨same x,(law x).2.2⟩,I,J,K,path,base,?_,?_,lo,hi⟩
  · rw [Code.executes_iff,Screen.execution]
    simp only [reverse_mask,Bool.false_eq_true,ite_false,ans,List.append_assoc,
      List.cons_append,List.nil_append]
  · have pair {α : Type} (xs : List α) (a b : α) :
        (xs ++ [a,b]).length = xs.length + 2 := by rw [List.length_append]; rfl
    rw [pair]
    exact prefix_price

#print axioms complete

end GMP.FourStars

