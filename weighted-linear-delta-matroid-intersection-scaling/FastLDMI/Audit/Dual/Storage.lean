import FastLDMI.Audit.Dual.Digit
import FastLDMI.Global.Legal.Digits
import FastLDMI.Audit.Signed.Restoration

/-!
# The exact command used by the scaling routines

The read after the numerical digit extracts a mask. We keep the duration
of the complete call, including the save, projection and the two sequence
joins. The parameters of the price estimate are independent of that time.
-/

open Finset LDMI Sum
namespace FastLDMI.Audit.Dual
open Scaling Numeric Numeric.Dispatch Numeric.Entry Numeric.Entry.StorageOps Numeric.Entry.Code Signed

variable {m i : ℕ} {K X : Type}
    {E : ChartEngine m i K X} {cache : Dynamic.Cache (width m i) m X}
    {C : StorageOps m i K X} {u α build extract query : ℕ}
    {b c : Fin i → ℤ} {x : ChartNode m i X}
    {out : Answer i (ChartNode m i X)} {t : ℕ} {h : 0 < m}

def Post (l : Limits) (E : ChartEngine m i K X) (C : StorageOps m i K X)
    (x : ChartNode m i X) (out : Answer i (ChartNode m i X)) (t : ℕ) : Prop :=
  ∃ a q, DigitRun l E x out.2 a ∧ C.read out.2.raw out.1 q ∧
    t = a.total + ((Clock.fields 1 1 0).basic + q + 2 + 4 + 1) + 1

variable [Field K] (s : C.Licensed E cache u α build extract query)

include s

theorem post {F : Finset (Fin i) → Prop} {A : StorageOps.Matrix m i K} {l : Limits}
    (p : Loaded E cache F A b x u α) (cmp : E.Comparator A b x)
    (n : l.n = E.n) (weights : Box b l.weight) (prices : Box (E.snap x).dual l.dual)
    (length : x.tree.lengthSum ≤ l.length)
    (run : ((C.entries h).finish E) x out t) :
    Post l E C x out t := by
  obtain ⟨y,_,_,⟨a,go,rfl⟩,⟨_,_,_,⟨z,_,read,rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩,rfl⟩ := run
  have checked := digit p.active s.dimensions p.good p.fresh p.zero cmp n weights prices
    length p.reset go
  change C.ReadRun y z _ at read
  cases read with
  | run r => exact ⟨_,_,checked,r,rfl⟩

theorem installed {F : Finset (Fin i) → Prop} {S : Seed m i K} {g : ℤ}
    {v : X} (cert : S.Cert F (marked b (fun _ => Driver.reset E.n)) g)
    (ok : ∃ d, F d)
    (run : C.mount (S,Driver.reset E.n,marked b (fun _ => Driver.reset E.n)) v t) :
    (E.snap ⟨S.tree,v⟩).dual = terminalSum S.prices := by
  obtain ⟨w,⟨j,a,_⟩,view,_⟩ := s.mount cert ok
  obtain ⟨rfl,rfl⟩ := s.det.mount a run
  change (E.views.face w).chart.price = _
  rw [view]
  rfl

end FastLDMI.Audit.Dual
