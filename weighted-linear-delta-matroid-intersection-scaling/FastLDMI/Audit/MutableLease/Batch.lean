import FastLDMI.Audit.MutableLease.Delivery

/-! # Recover all edit calls, including the two initial admissions, from a scan

A scan may stop before exhausting its unprocessed reply list. No search
for a suitable suffix or choice of a packet tree is part of the run. -/

open LDMI
namespace FastLDMI.Audit.MutableLease
open Blocking.Route.Pipe Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Steps Micro
noncomputable section
set_option maxHeartbeats 140000

open Blocking.Route Blocking.Route.Pipe.Memo.Conveyor
open Control
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] (w : Zone I X K)
local notation "Bk" => CacheBook I X K
local notation "Fd" => ForkData I X K
local notation "Si" => Sides I
local notation "Pick" => Bk × Reply I K


open Tokens
variable {st st' : List (Stroke I X K)} {rs rs' : List (Reply I K)}
  {m : PhysicalState I X K}
  {x : MM.Result (PhysicalAnswer I X K)} {q : MM.Result (List (Reply I K))}

theorem from_one (h : ReadOne w st rs m st' rs' x) :
    ∃ j : PacketLog I X K, j.valid ∧ st = j.strokes ++ st' ∧ rs = j.answers ++ rs' ∧
      x = packetMachine w j m := by
  cases h with
  | @cached j => exact ⟨.skip j,trivial,rfl,rfl,rfl⟩
  | @fresh j _ _ _ _ _ _ h =>
    obtain ⟨d,a,rfl,rfl,rfl⟩ := h.recover
    exact ⟨.play j d,a,rfl,rfl,rfl⟩

theorem from_scan (h : Tokens.Scan w st rs m q) :
    ∃ (ps : List (PacketLog I X K)) (unused : List (Reply I K)), (∀ p ∈ ps, p.valid) ∧
      st = ps.flatMap PacketLog.strokes ∧ rs = ps.flatMap PacketLog.answers ++ unused ∧
      q = packetLoop w ps m := by
  induction h with
  | done => exact ⟨[],_,by simp,rfl,rfl,rfl⟩
  | step a _ ih =>
    obtain ⟨p,g,b,c,e⟩ := from_one w a
    obtain ⟨l,t,u,i,j,f⟩ := ih
    refine ⟨p::l,t,List.forall_mem_cons.mpr ⟨g,u⟩,?_,?_,?_⟩
    · rw [b,i,List.flatMap_cons]
    · rw [c,j,List.flatMap_cons,List.append_assoc]
    rw [f,e]
    rfl

theorem from_handle (h : Tokens.Scan w st rs m q) (clear : Finset I) (k : clear = ∅) :
    ∃ (ps : List (PacketLog I X K)) (unused : List (Reply I K)), (∀ p ∈ ps, p.valid) ∧
      st = ps.flatMap PacketLog.strokes ∧ rs = ps.flatMap PacketLog.answers ++ unused ∧
      FromHandle w clear (process w ps m) q := by
  obtain ⟨ps,u,a,b,c,rfl⟩ := from_scan w h
  exact ⟨ps,u,a,b,c,handle _ _ k _ _ (process_exact w ps m)⟩

end
end FastLDMI.Audit.MutableLease
