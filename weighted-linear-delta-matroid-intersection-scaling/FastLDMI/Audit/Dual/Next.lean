import FastLDMI.Audit.Dual.Start

/-!
# A checked warm start at every binary refinement

The prefix in the new entry is bounded by the scaling driver's existing
Shield estimate on the updated pending table. The bound is used even
for negative prefixes and for a zero-length array.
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

theorem next (state : Correct E cache A v)
    (bound : Shield.Bounded E.n W w.1)
    (r : advance ((C.entries h).program E) v w t) :
    advance (annotated h E C A W) v w t ∧ Correct E cache A w := by
  rcases v with ⟨⟨⟨A₀,l⟩,p,z⟩,old⟩
  rcases state with ⟨h₁,h₂,saved⟩
  change A₀ = A at h₁
  change l = Driver.reset E.n at h₂
  subst A₀ l
  rcases r with ⟨a,_,_,⟨v,_,_,⟨rfl,rfl⟩,⟨out,_,⟨arg,_,q,⟨rfl,rfl⟩,go,rfl⟩,rfl,rfl⟩,rfl⟩,
    ⟨rfl,rfl⟩,rfl⟩
  let d := heads (fun i => refineDigit (p / 2) (z i))
  have follows : Follows (heads z) d := fun j => refined _ _
  have width : rangeBound d ≤ Shield.width E.n W :=
    Finset.sup_le (fun j _ => bound.digit j)
  have law := s.digits h rate A alt ok iso
  obtain ⟨out',done,_,actual,_⟩ := law.carry (heads z) d old saved follows
  obtain ⟨rfl,rfl⟩ := (s.det.functional s.engine h).deterministic.2 go actual
  have checked := carry_pass s ok saved follows (h:=h) go
  refine ⟨?_,rfl,rfl,done⟩
  exact ⟨_,_,_,⟨_,_,_,⟨rfl,rfl⟩,⟨_,_,⟨_,_,_,⟨rfl,rfl⟩,
      ⟨d,rfl,width,checked⟩,rfl⟩,rfl,rfl⟩,rfl⟩,⟨rfl,rfl⟩,rfl⟩

theorem chain (hc : ∀ j, (c j).natAbs ≤ sourceBound E.n W)
    (state : Correct E cache A v)
    (r : Shield.Chain E.n W c ((C.entries h).program E) v w t) :
    digitLoop (annotated h E C A W) v w t := by
  induction r with
  | stop v _ _ e => exact .stop v e
  | step hold _ go act _ _ ih =>
    have bound := ((hold.step go act).1).bounded s.dimensions.positive hc
    obtain ⟨run,after⟩ := next s rate alt ok iso state bound act
    exact .step go run (ih after)

end FastLDMI.Audit.Dual
