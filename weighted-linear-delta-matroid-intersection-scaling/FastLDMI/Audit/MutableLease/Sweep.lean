import FastLDMI.Audit.MutableLease.Replay

/-! # A complete replay has one packet scan at each layer

The lower layers run first. Their answers are the only reply stream
used in parsing the current layer. -/

open LDMI
namespace FastLDMI.Audit.MutableLease
open Blocking.Route Blocking.Route.Pipe Blocking.Route.Pipe.Memo
  Blocking.Route.Pipe.Memo.Conveyor Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Control Steps EpochAudit
noncomputable section

set_option maxHeartbeats 190000
set_option maxRecDepth 2600
set_option synthInstance.maxSize 2300

variable {I X K D A : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {L clear : Finset I}
    {r : LocalData I K} {M : I → I → K} {hs : List (Finset I)}
    {d : Digest I X K} {doc : Dossier I X K} {rs : List (Reply I K)}
    {ps : List (PacketLog I X K)}
local notation "Packets" => List (PacketLog I X K)
local notation "Replies" => List (Reply I K)


inductive Sweep (r : LocalData I K) (M : I → I → K) (w : Zone I X K) :
    Finset I → List (Finset I) → Dossier I X K → Account I X K Replies → Prop
  | bottom {L es} :
      Sweep r M w L [] ⟨[],es⟩ (Account.plain I X K (startLower (sourceLoop w es)))
  | more {L H hs d} {a : Digest I X K} {t ps} :
      Sweep r M w (L \ H) hs d t →
      Reading (ReplayMarks.collectLoop r M ((w.atLive L).slab H) a.2).value t.value ps →
      Sweep r M w L (H::hs) (d.add a) (both t (emit r M ((w.atLive L).slab H) a ps))

variable {p q : Account I X K (List (Reply I K))} {y : MM.Result (List (Reply I K))}

theorem Sweep.sound (e : clear = ∅) (h : Sweep r M w L hs doc p) :
    ReplayMarks.Layers r M w L hs doc (p.total clear) ∧ p.Valid clear ∧
      p.layers.length = hs.length := by
  induction h with
  | bottom => exact ⟨.bottom,by simp [Account.Valid,Account.plain],rfl⟩
  | @more L H hs d a t ps _ k ih =>
    refine ⟨?_,both_valid ih.2.1 (emit_valid (d:=a) e k),?_⟩
    · rw [both_total,emit_total (d:=a) e k]
      exact .more ih.1 ⟨_,k,rfl⟩
    simp only [both,emit,List.length_append,List.length_cons,List.length_nil,ih.2.2]

theorem Sweep.unique (h : Sweep r M w L hs doc p) (g : Sweep r M w L hs doc q) : p = q := by
  generalize e : doc = d' at g
  induction h generalizing q d' with
  | bottom => cases g; cases e; rfl
  | @more L H hs d a t ps _ k ih =>
    cases g with
    | @more _ _ _ d' a' t' ps' v b =>
      have n : a = a' ∧ d = d' := by
        cases d; cases d'; simp [Dossier.add] at e ⊢; tauto
      obtain ⟨rfl,rfl⟩ := n
      obtain rfl := ih _ rfl v
      rw [k.unique b]

theorem recover (e : clear = ∅) (h : ReplayMarks.Layers r M w L hs doc y) :
    ∃ p, Sweep r M w L hs doc p ∧ y = p.total clear := by
  induction h with
  | bottom => exact ⟨_,.bottom,rfl⟩
  | @more L H hs d a t u _ k ih =>
    obtain ⟨t',v,rfl⟩ := ih
    obtain ⟨ps,b,rfl⟩ := k
    refine ⟨_,.more v b,?_⟩
    rw [both_total,emit_total (d:=a) e b]

end
end FastLDMI.Audit.MutableLease
