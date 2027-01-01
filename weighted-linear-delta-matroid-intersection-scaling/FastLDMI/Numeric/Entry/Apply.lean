import FastLDMI.Numeric.Entry.Code.Bound
import FastLDMI.Numeric.Entry.Interface

/-!
# Closing the two digit constructors against physical storage

The first task materializes the padded input. The second builds its
matrix directly from the old exit forest, writes every auxiliary row
and reorients the real pairs. Both supply all the preconditions needed
by the scaling and numerical drivers.
-/

open Finset LDMI Sum

namespace FastLDMI.Numeric.Entry.StorageOps

open Code Scaling Dispatch

variable {X K : Type} {m i : ℕ} [Field K]
    {C : StorageOps m i K X} {E : ChartEngine m i K X}
    {u α build extract query : ℕ}

def cost (n build extract : ℕ) := carryClock extract (50000*n^2) build

theorem cost_eq (n build extract : ℕ) :
    cost n build extract = 50000*n^2 + build + extract + 21 := by
  simp only [cost,carryClock,mountClock,Clock.fields]
  omega

namespace Spec

variable (s : C.Spec E u α build extract query)
include s

theorem sign (h : 0 < m) (A : Code.First.M i K) (a : Alt A) (z : First.isolated A)
    (ok : ∃ d, Complete A d) (b : Fin i → ℤ) (sgn : ∀ j, b j = -1 ∨ b j = 0) :
    ∃ B x, Task.Under (C.entries h).first (incoming A (Driver.reset E.n) b) x
      (cost E.n build extract) ∧ E.Prepared (Complete A) B b x u α ∧
      Engine.firstFloor E.n ≤ (E.snap x).potential b := by
  let t := incoming A (Driver.reset E.n) b
  have size : Fintype.card (Fin (2*i)) ≤ E.n := by
    rw [Fintype.card_fin]
    have f := s.fits
    unfold width at f
    omega
  have cert : (Code.First.result h t).Cert (Complete A)
      (marked b (fun _ => Driver.reset E.n)) (Engine.firstFloor E.n) :=
    (Sign.cert a z (⟨0,h⟩ : Fin m) sgn size).rename (forSign m i)
  obtain ⟨x,⟨k,store,cost⟩,p,g⟩ := s.prepare cert ok
  refine ⟨_,_,⟨_,.run store,?_⟩,p,g⟩
  have le := Code.First.time K h s.positive s.fits t
  rw [cost_eq]
  simp only [mountClock,Clock.fields]
  unfold t at le
  omega

theorem refine (h : 0 < m) (A : Code.First.M i K) (ok : ∃ d, Complete A d)
    (b b' : Fin i → ℤ) (v : Answer i (ChartNode m i X))
    (old : Entries.Stored E (Complete A) b v) (step : Follows b b') :
    ∃ B x, Task.Under (C.entries h).carry
      (incoming A (Driver.reset E.n) b',v) x (cost E.n build extract) ∧
      E.Prepared (Complete A) B b' x u α ∧ E.previous b v.2 ≤ (E.snap x).potential b' := by
  obtain ⟨mask,B,same,done⟩ := old
  obtain ⟨P,⟨q,read,le⟩,rep⟩ := s.forest done
  have canopy : P.ExitTable (Scaling.support v.1)
      (Canopy.twice b (fun j => ((E.face v.2).marks j).z)) (Complete A) := by
    rw [mask,← same]
    exact rep.table done.normal.valid done.done
  let t := (incoming A (Driver.reset E.n) b',v)
  let i₀ := refineInput t P
  have cert : (Carry.result i₀).Cert (Complete A) (marked b' (fun _ => Driver.reset E.n))
      (E.previous b v.2) := by
    have e := (canopy.digit done.marks step)
    dsimp only at e
    rw [mask] at e
    have r := e.rename (forCarry m i)
    unfold Carry.result Carry.support
    change (P.restore (Scaling.support v.1) _ |>.rename _).Cert _ _ _
    rw [mask]
    exact r
  obtain ⟨x,⟨k,store,cost⟩,p,g⟩ := s.prepare cert ok
  refine ⟨_,_,⟨_,.run read store,?_⟩,p,g⟩
  have lim := Carry.time K s.positive s.fits i₀
  rw [cost_eq]
  simp only [carryClock,mountClock,Clock.fields]
  unfold i₀ t at lim
  omega

theorem laws (h : 0 < m) (A : Code.First.M i K)
    (a : Alt A) (ok : ∃ d, Complete A d) (z : First.isolated A) :
    (C.entries h).Laws E A (Complete A) (cost E.n build extract) (query+2) u α := by
  refine ⟨s.sign h A a z ok,s.refine h A ok,?_⟩
  intro b B y _ done
  obtain ⟨bits,⟨k,r,p⟩,eq⟩ := s.read done
  exact ⟨bits,⟨_,.run r,by simp only [Clock.fields]; omega⟩,eq⟩

end Spec
end FastLDMI.Numeric.Entry.StorageOps
