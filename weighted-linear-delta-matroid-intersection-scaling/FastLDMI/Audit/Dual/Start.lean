import FastLDMI.Audit.Dual.Annotate

/-! # The actual sign call starts the annotation invariant -/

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

def Correct (E : ChartEngine m i K X) (cache : Dynamic.Cache (width m i) m X)
    (A : Instance i K) (v : Stage (Instance i K) (Result m i X) i) : Prop :=
  v.1.1.1 = A ∧ v.1.1.2 = Driver.reset E.n ∧
    Saved E cache (Complete A) (heads v.1.2.2) v.2

def startTask (P : Routines (Instance i K) (Result m i X) i) :=
  Task.seq (Task.seq (prep _ _) (place _ _)) (boot P)

variable (s : C.Licensed E cache u α build extract query)
    (rate : Rate E.data.M E.Q u f) (alt : Alt A) (ok : ∃ d, Complete A d)
    (iso : First.isolated A)

include s rate alt ok iso

theorem start (hc : ∀ j, (c j).natAbs ≤ sourceBound E.n W)
    (r : startTask ((C.entries h).program E) (A,E.n,c) v t) :
    startTask (annotated h E C A W) (A,E.n,c) v t ∧ Correct E cache A v := by
  rcases r with ⟨p,_,_,⟨a,_,_,run,atPlace,rfl⟩,g,rfl⟩
  obtain ⟨_,init,_⟩ := prep_run A c s.dimensions.positive
  obtain ⟨e,_⟩ := Shield.prep_det run init
  subst a
  obtain ⟨k,_,_,_,tr,_⟩ :=
    place_run A (Driver.reset E.n) (amplified E.n c) (k:=horizon E.n W)
      (fun j => fits_horizon (amplified_bound (hc j)))
  obtain ⟨e,_⟩ := Shield.place_det atPlace tr
  subst p
  rcases g with ⟨out,q,⟨arg,a,k',⟨rfl,rfl⟩,first,rfl⟩,rfl,rfl⟩
  let d := heads (signs (amplified E.n c) k)
  have sgn : ∀ j, d j = -1 ∨ d j = 0 := fun j => signDigits _ _
  have law := s.digits h rate A alt ok iso
  obtain ⟨out',saved,_,actual,_⟩ := law.initial d sgn
  obtain ⟨rfl,rfl⟩ := (s.det.functional s.engine h).deterministic.1 first actual
  have checked := sign_pass s alt iso ok sgn (h:=h) first
  refine ⟨⟨_,_,_,⟨_,_,_,run,atPlace,rfl⟩,?_,rfl⟩,rfl,rfl,saved⟩
  exact ⟨_,_,⟨_,_,_,⟨rfl,rfl⟩,⟨d,rfl,sgn,checked⟩,rfl⟩,rfl,rfl⟩

end FastLDMI.Audit.Dual
