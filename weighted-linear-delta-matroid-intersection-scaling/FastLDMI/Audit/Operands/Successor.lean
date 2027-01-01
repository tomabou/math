import FastLDMI.Audit.Harvest.Tape
import FastLDMI.Audit.Harvest.Search
import FastLDMI.Audit.Harvest.Names
import FastLDMI.Audit.DemandTrace.Number

/-! # The incoming counter in successor clauses

Both loops are entered with the current fuel. The positive clause
uses a decrement and the returned smaller counter. No construction of
the incoming fuel from its predecessor is necessary.
-/
namespace FastLDMI.Audit.Operands.Service
open LDMI Arbor
noncomputable section

variable {k m : ℕ} {V K : Type}

/-- The slot record uses the two pairs produced by the index program.
The last four fields in its constructor are proofs. -/
theorem numbering_exact (z : k+2 ≤ m) :
    (HarvestTrace.numbering z).act.Emits (Harvest.Slot.ofBound z) (40+k*5+m*11) := by
  obtain ⟨v,t⟩ := (HarvestTrace.numbering z).ok
  refine ⟨v.trans (Harvest.Code.numbering_val z),t.trans ?_⟩
  have a := DemandTrace.tab_time (Redo.slots k)
    (p:=fun i => Pulse.ref (⟨i.val,by omega⟩ : Fin m)) (k:=1) (fun _ => rfl)
  have b := DemandTrace.tab_time (Redo.slots m)
    (p:=fun i => Pulse.restrict k i.val) (k:=7) (fun i => Pulse.restrict_time k i.val)
  rw [Redo.slots_len] at a b
  simp only [Harvest.Code.numbering,Harvest.Code.indices,Pulse.verified_time,
    Pulse.bind_time,Pulse.ref_time,Pulse.plus,Pulse.join,Pulse.fst,Pulse.snd,a,b]
  omega

theorem advance_exact {p : Fin (k+1) → Pulse Bool} (u : ∀ i, HarvestTrace.Replay (p i))
    (n s : ℕ) :
    let z := (HarvestTrace.advance u (n+1) s).act
    let a := (HarvestTrace.advance u n (s+s)).act
    let b := (HarvestTrace.propose u s a.value).act
    if k < s then z.Emits 0 13 else z.Emits b.value (17+a.events.length+b.events.length) := by
  obtain ⟨v,t⟩ := (HarvestTrace.advance u (n+1) s).ok
  obtain ⟨i,j⟩ := (HarvestTrace.advance u n (s+s)).ok
  have h := (HarvestTrace.propose u s (Pulse.advance p n (s+s)).val).ok
  dsimp only
  rw [i,j,h.1,h.2]
  simp only [Steps.Evaluation.Emits,v,t]
  rw [Pulse.advance]
  by_cases c : k < s <;>
    simp only [Pulse.bind_val,Pulse.bind_time,Pulse.minus,Pulse.lt,Pulse.test_val,
      Pulse.test_time,Pulse.ref_val,Pulse.ref_time,Pulse.plus,decide_eq_true_eq,c,
      if_true,if_false,true_and] <;> omega

variable [DecidableEq V] [Field K] [DecidableEq K]
open Unroll

theorem extract_exact (d : Axis V) (n : ℕ) (x : Stripe V K) (r : List (Event V K)) :
    let y := (HarvestTrace.extract d (n+1) x r).act
    let a := (HarvestTrace.search d x).act
    match a.value with
    | none => y.Emits (x,r) (14+a.events.length)
    | some z =>
      let b := (HarvestTrace.pop d x z).act
      let c := (HarvestTrace.extract d n b.value.1 (b.value.2 :: r)).act
      y.Emits c.value (25+a.events.length+b.events.length+c.events.length) := by
  obtain ⟨v,t⟩ := (HarvestTrace.extract d (n+1) x r).ok
  obtain ⟨a,b⟩ := (HarvestTrace.search d x).ok
  dsimp only
  rw [a]
  simp only [Steps.Evaluation.Emits,v,t,b]
  rw [Unroll.extract]
  simp only [Pulse.bind_val,Pulse.bind_time,Pulse.minus,Pulse.cases_val,Pulse.cases_time]
  cases e : (Unroll.search d x).val with
  | none => simp only [Pulse.join,true_and]; omega
  | some z =>
    obtain ⟨g,h⟩ := (HarvestTrace.pop d x z).ok
    let p := (Unroll.pop d x z).val
    obtain ⟨j,l⟩ := (HarvestTrace.extract d n p.1 (p.2 :: r)).ok
    simp only [Steps.Evaluation.Emits,v,t,b,h,Pulse.fst,Pulse.snd,Pulse.cons,
      Pulse.ref_val,Pulse.ref_time]
    rw [g,j,l]
    exact ⟨rfl,by dsimp only [p]; omega⟩

end
end FastLDMI.Audit.Operands.Service
