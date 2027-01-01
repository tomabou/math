import FastLDMI.Audit.Epoch.Causal
import FastLDMI.Audit.Epoch.Online

/-! Uniqueness of the recovered event log is independent of the
algebraic correctness argument. Both controller invocations use the
explicit numerical table of the successful trial. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
open Finset LDMI Micro Arms.Dag Spool Control Lite Lite.Station
noncomputable section

variable {I X K D P Q R J : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {C E F G L : Finset I} {A : I → I → K}
    {p : Driver I P Q R} {s : R} {g : P → R} {e : Pulse I Q} {k : Controller w p}
    {v : Tower I Q J} {τ : Tower I P R} {μ : List X} {hs : List (Finset I)}
    {n m t W cap fuel batch lim : ℕ} {xs : List P} {recpt : Receipt I K D Q}

variable {r : LocalData I K} {M : I → I → K} {c : Script X K D W τ}
    {win : Bool} {us : List P} {l v : Sheet τ} {q₀ q₁ : MM.Result (Sheet τ)}

theorem PhysicalLog.unique (h : PhysicalLog r M c s xs win l)
    (g : PhysicalLog r M c s us win v) (e : Compatible win xs us) :
    xs = us ∧ l = v := by
  induction c generalizing win with
  | finish =>
    obtain ⟨_,a⟩ := h
    obtain ⟨_,b⟩ := g
    cases a <;> cases b <;> exact ⟨rfl,Subsingleton.elim (α:=Unit) ..⟩
  | layer _ _ k d ih =>
    cases s
    rw [PhysicalLog] at h g
    obtain ⟨_,_,a,t⟩ := h
    obtain ⟨_,_,b,u⟩ := g
    obtain ⟨y,z⟩ := ih t u (a.compare b e)
    obtain ⟨j,_,p,q⟩ := a.rigid b e y
    exact ⟨j,Prod.ext (Prod.ext p q) z⟩

theorem ReplayOn.unique (h : ReplayOn r M c s xs win q₀) (g : ReplayOn r M c s xs win q₁) :
    q₀ = q₁ := by
  have k := (h.1.unique g.1 (.id ..)).2
  exact agree k (by rw [h.2,k,g.2])

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
