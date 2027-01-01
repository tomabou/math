import FastLDMI.Audit.Dual.Next
import FastLDMI.Audit.Dual.Erase

/-!
# End-to-end erasure and annotation

The callback annotations are sufficient for, and necessary on, the exact
integer optimizer execution. Both sides use the same output mask and time.
The assumptions are exactly those of StorageOps.Licensed.optimize.
-/

open Finset LDMI Sum
namespace FastLDMI.Audit.Dual
open Scaling Numeric Numeric.Dispatch Numeric.Entry Numeric.Entry.StorageOps Numeric.Entry.Code Signed

variable {m i : ℕ} {K X : Type}
    {E : ChartEngine m i K X} {cache : Dynamic.Cache (width m i) m X}
    {C : StorageOps m i K X} {u α build extract query : ℕ}
    {b c : Fin i → ℤ} {x : ChartNode m i X}
    {out : Answer i (ChartNode m i X)} {t : ℕ} {h : 0 < m}
open Scaling.Driver
variable [Field K] {A : Instance i K} {W f : ℕ}
    {v w : Stage (Instance i K) (Result m i X) i}

variable (s : C.Licensed E cache u α build extract query)
    (rate : Rate E.data.M E.Q u f) (alt : Alt A) (ok : ∃ d, Complete A d)
    (iso : First.isolated A)

include s rate alt ok iso

theorem replay (hc : ∀ j, (c j).natAbs ≤ sourceBound E.n W)
    (answer : Fin i → Bool) (ticks : ℕ) :
    Driver.optimize ((C.entries h).program E) (A,E.n,c) answer ticks ↔
      Driver.optimize (annotated h E C A W) (A,E.n,c) answer ticks := by
  refine ⟨?_,fun p => erase.map p⟩
  rintro ⟨out,q,k,solve,last,rfl⟩
  obtain ⟨v,_,_,⟨x,_,_,p,r,rfl⟩,finish,rfl⟩ :=
    (Shield.exact_run s.dimensions.positive hc).mp solve
  obtain ⟨head,state⟩ := start s rate alt ok iso hc p
  have tail := chain s rate alt ok iso hc state r
  exact ⟨out,_,k,⟨v,_,_,⟨x,_,_,head,tail,rfl⟩,finish,rfl⟩,last,rfl⟩

/-- There is just one output and clock even allowing a choice of the
ordinary or the range-annotated description of the same execution. -/
theorem optimizer (h : 0 < m) (hc : ∀ j, (c j).natAbs ≤ sourceBound E.n W) :
    ∃ v k,
      (∀ y t, Driver.optimize ((C.entries h).program E) (A,E.n,c) y t ↔ y = v ∧ t = k) ∧
      (∀ y t, Driver.optimize (annotated h E C A W) (A,E.n,c) y t ↔ y = v ∧ t = k) ∧
      Minimum (Complete A) c (Scaling.support v) ∧
      k ≤ (horizon E.n W + 1) * (Entries.priceBound E (cost E.n build extract) (query+2)
        f (7*α) + 1024*E.n) + 2 := by
  obtain ⟨v,k,p,g,bound⟩ := s.optimize h rate A alt ok iso c hc
  exact ⟨v,k,p,fun y t => (replay s rate alt ok iso hc y t).symm.trans (p y t),g,bound⟩

end FastLDMI.Audit.Dual
