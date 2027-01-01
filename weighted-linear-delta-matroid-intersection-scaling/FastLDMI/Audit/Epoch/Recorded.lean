import FastLDMI.Audit.Epoch.OnLog

/-! Every event of the synchronous replay has the same permissions
as a checkpointed run. The charged event log itself is unchanged. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
open Finset LDMI Micro Arms.Dag Spool Control Lite Lite.Station
noncomputable section

variable {I X K D P Q R J : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {C E F G L : Finset I} {A : I → I → K}
    {p : Driver I P Q R} {s : R} {g : P → R} {e : Pulse I Q} {k : Controller w p}
    {v : Tower I Q J} {τ : Tower I P R} {μ : List X} {hs : List (Finset I)}
    {n m t W cap fuel batch lim : ℕ} {xs : List P} {recpt : Receipt I K D Q}

def Recorded (C : Finset I) : {P R : Type} → {τ : Tower I P R} →
    {c : Script X K D W τ} → {a : Signal I P} →
    Network A c a → R → Tags τ → List P → List (Tag I) → Sheet τ → Prop
  | _,_,_,_,_,.endpt,_,_,_,_,_ => True
  | _,_,_,_,_,.layer _ f n,s,z,xs,ts,log =>
    ∃ ys l, OnLog f C s.1 z.1 xs ts ys l log.1.1 log.1.2 ∧ Recorded C n s.2 z.2 ys l log.2

theorem recorded {c : Script X K D W τ} {a : Signal I P} {net : Network A c a}
    {win : Bool} {j : Spool.Bill I} {z : Tags τ} {ts : List (Tag I)} {log : Sheet τ}
    (h : Causal τ s xs win j log) (v : Prepared C net s z)
    (paid : j.columns ⊆ C) (inputs : a.ready C xs ts) :
    Recorded C net s z xs ts log := by
  induction net generalizing win j ts with
  | endpt => trivial
  | layer _ f _ ih =>
    rw [Causal] at h
    obtain ⟨_,_,_,d,g,rfl⟩ := h
    obtain ⟨_,l,t⟩ := covered_log f d v.1 (subset_union_left.trans paid) inputs
    exact ⟨_,_,l,ih g v.2 (subset_union_right.trans paid) t⟩

theorem covered_replay {c : Script X K D W τ} {a : Signal I P} {net : Network A c a}
    {win : Bool} {j : Spool.Bill I} {z : Tags τ} {ts : List (Tag I)} {log : MM.Result (Sheet τ)}
    (h : Replay c s xs win log) (pure : Spool.Exact τ s xs win j)
    (v : Prepared C net s z) (paid : j.columns ⊆ C) (inputs : a.ready C xs ts) :
    Recorded C net s z xs ts log.value ∧ log.cost = scriptPrice c log.value := by
  obtain ⟨_,d,u⟩ := h
  obtain ⟨_,g⟩ := Causal.exists_of_exact pure
  have h₀ := (d.unique g (.id ..)).2.1
  exact ⟨recorded d v (h₀.symm ▸ paid) inputs,u⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
