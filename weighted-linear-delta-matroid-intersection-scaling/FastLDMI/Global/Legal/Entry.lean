import FastLDMI.Global.Legal.Loaded

/-! # The sign and carry constructions mount the same physical invariant -/

open Finset LDMI Sum
namespace FastLDMI.Numeric.Entry.StorageOps
open Code Scaling Dispatch

noncomputable section
variable {X K : Type} {m i : ℕ} [Field K]
    {C : StorageOps m i K X} {E : ChartEngine m i K X}
    {P : Dynamic.Cache (width m i) m X}
    {u α build extract query f : ℕ} {S : Seed m i K} {b : Fin i → ℤ}
    {F : Finset (Fin i) → Prop} {g : ℤ}

theorem Licensed.prepare (s : C.Licensed E P u α build extract query)
    (h : S.Cert F (marked b (fun _ => Driver.reset E.n)) g) (ok : ∃ d, F d) :
    let l := Driver.reset E.n
    let c := marked b (fun _ => l)
    ∃ x, Task.Under C.mount (S,l,c) x build ∧ Loaded E P F S.mat b ⟨S.tree,x⟩ u α ∧
      g ≤ (E.snap ⟨S.tree,x⟩).potential b := by
  obtain ⟨x,run,view,good,clr,zero,calls⟩ := s.mount h ok
  refine ⟨x,run,⟨h.family,⟨good,?_⟩,?_,clr,zero,calls⟩,?_⟩
  · unfold Engine.face
    rw [view]
    exact h.valid ok b _ rfl
  · intro j
    unfold Engine.face
    rw [view]
    rfl
  · unfold Engine.snap Engine.face
    rw [view]
    exact h.potential _ _

namespace Licensed

variable (s : C.Licensed E P u α build extract query)
include s

theorem sign (h : 0 < m) (A : Code.First.M i K) (a : Alt A) (z : First.isolated A)
    (ok : ∃ d, Complete A d) (b : Fin i → ℤ) (sgn : ∀ j, b j = -1 ∨ b j = 0) :
    ∃ B x, Task.Under (C.entries h).first (incoming A (Driver.reset E.n) b) x
      (cost E.n build extract) ∧ Loaded E P (Complete A) B b x u α ∧
      Engine.firstFloor E.n ≤ (E.snap x).potential b := by
  let t := incoming A (Driver.reset E.n) b
  have size : Fintype.card (Fin (2*i)) ≤ E.n := by
    rw [Fintype.card_fin]
    have f := s.dimensions.terms
    unfold width at f
    omega
  have cert : (Code.First.result h t).Cert (Complete A)
      (marked b (fun _ => Driver.reset E.n)) (Engine.firstFloor E.n) :=
    (Sign.cert a z (⟨0,h⟩ : Fin m) sgn size).rename (forSign m i)
  obtain ⟨x,⟨k,store,cost⟩,p,g⟩ := s.prepare cert ok
  refine ⟨_,_,⟨_,.run store,?_⟩,p,g⟩
  have le := Code.First.time K h s.dimensions.positive s.dimensions.terms t
  rw [cost_eq]
  simp only [mountClock,Clock.fields]
  unfold t at le
  omega

theorem refine (h : 0 < m) (A : Code.First.M i K) (ok : ∃ d, Complete A d)
    (b b' : Fin i → ℤ) (v : Answer i (ChartNode m i X))
    (old : Saved E P (Complete A) b v) (step : Follows b b') :
    ∃ B x, Task.Under (C.entries h).carry
      (incoming A (Driver.reset E.n) b',v) x (cost E.n build extract) ∧
      Loaded E P (Complete A) B b' x u α ∧ E.previous b v.2 ≤ (E.snap x).potential b' := by
  obtain ⟨⟨mask,B,same,done⟩,clear⟩ := old
  obtain ⟨P,⟨q,read,le⟩,rep⟩ := s.forest done clear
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
  have lim := Carry.time K s.dimensions.positive s.dimensions.terms i₀
  rw [cost_eq]
  simp only [carryClock,mountClock,Clock.fields]
  unfold i₀ t at lim
  omega

end Licensed

end
end FastLDMI.Numeric.Entry.StorageOps
