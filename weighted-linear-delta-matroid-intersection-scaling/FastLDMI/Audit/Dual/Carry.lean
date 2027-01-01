import FastLDMI.Audit.Dual.Canopy

/-!
# The exact warm-start call

The existential canopy is the output of the forest read in this call.
Determinacy identifies the very same data and time in the certificate
used to justify the warm start.
-/

open Finset LDMI Sum
namespace FastLDMI.Audit.Dual
open Scaling Numeric Numeric.Dispatch Numeric.Entry Numeric.Entry.StorageOps Numeric.Entry.Code Signed

variable {m i : ℕ} {K X : Type}
    {E : ChartEngine m i K X} {cache : Dynamic.Cache (width m i) m X}
    {C : StorageOps m i K X} {u α build extract query : ℕ}
    {b c : Fin i → ℤ} {x : ChartNode m i X}
    {out : Answer i (ChartNode m i X)} {t : ℕ} {h : 0 < m}
variable {v : Answer i (ChartNode m i X)}

variable [Field K] (s : C.Licensed E cache u α build extract query)

include s

theorem carry_start {A : Entry.Code.First.M i K} (ok : ∃ d, Complete A d)
    (old : Saved E cache (Complete A) b v) (step : Follows b c)
    (work : C.CarryRun (incoming A (Driver.reset E.n) c,v) x t) :
    ∃ P j, C.forest v.2.raw P j ∧
      Box (E.snap x).dual (carryLimits E.n c P).dual ∧
      x.tree.lengthSum = P.tree.lengthSum := by
  obtain ⟨⟨mask,B,same,done⟩,clear⟩ := old
  obtain ⟨P,⟨q,read,_⟩,rep⟩ := s.forest done clear
  have canopy : P.ExitTable (Scaling.support v.1)
      (Canopy.twice b (fun j => ((E.face v.2).marks j).z)) (Complete A) := by
    rw [mask,← same]
    exact rep.table done.normal.valid done.done
  let arg := (incoming A (Driver.reset E.n) c,v)
  let w := refineInput arg P
  have cert : (Carry.result w).Cert (Complete A) (marked c (fun _ => Driver.reset E.n))
      (E.previous b v.2) := by
    have e := canopy.digit done.marks step
    dsimp only at e
    rw [mask] at e
    have r := e.rename (forCarry m i)
    unfold Carry.result Carry.support
    change (P.restore (Scaling.support v.1) _ |>.rename _).Cert _ _ _
    rw [mask]
    exact r
  cases work with
  | run release mount =>
    obtain ⟨rfl,rfl⟩ := s.det.forest read release
    have e := installed s cert ok mount
    refine ⟨P,q,read,?_,rfl⟩
    rw [e]
    exact (carried w E.n c).1

theorem carry_pass {A : Entry.Code.First.M i K} (ok : ∃ d, Complete A d)
    (old : Saved E cache (Complete A) b v) (step : Follows b c)
    (run : ((C.entries h).program E).next (incoming A (Driver.reset E.n) c,v) out t) :
    ∃ x a k P j, C.CarryRun (incoming A (Driver.reset E.n) c,v) x a ∧
      C.forest v.2.raw P j ∧ Post (carryLimits E.n c P) E C x out k ∧ t = a+k+1 := by
  obtain ⟨x,a,k,go,solve,clock⟩ := run
  obtain ⟨B,y,⟨j,h₀,_⟩,p,lo⟩ := s.refine h A ok b c v old step
  obtain ⟨rfl,rfl⟩ := (s.det.functional s.engine h).carry go h₀
  have size : i ≤ E.n := by simpa using s.dimensions.pairs
  obtain ⟨P,q,read,cell,length⟩ := carry_start s ok old step go
  obtain ⟨⟨_,_,same,done⟩,_⟩ := old
  have cmp := p.reset.refine size done (same.trans p.family.symm) step lo
  exact ⟨x,a,k,P,q,go,read,post s p cmp rfl (range_spec c) cell length.le solve,clock⟩

end FastLDMI.Audit.Dual
