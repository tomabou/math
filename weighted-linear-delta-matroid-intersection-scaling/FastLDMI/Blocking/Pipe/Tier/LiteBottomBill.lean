import FastLDMI.Blocking.Pipe.Tier.LiteTerminalBill

/-! Sum the terminal charge on the innermost list without double counting sibling events. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {q : Room d} {s : Domain I} {D P Q R J : Type}
    {p : Driver I P Q R} {st : R} {g : P → R} {r : R} {ep : Pulse I Q}

open Flow
variable {rq : Room w.plan.slot} {limit W depth L₀ W₀ : ℕ}
    {σ : ℕ → X} {z : Layout I q} {μ : List X} {hs : List (Finset I)}
    {bill : Spool.Bill I} {xs : List P} {ys : List Q} {win : Bool}
    {ln : Memo.Link X I K} {cap : ℕ} {bids : List (Bid D I K)}

namespace Station
variable {g₀ : Pilot w rq hs} {u₀ : TrackList w rq L hs}
   {lower : Assembly I (Mail X I K)}


variable {π : Ports X} {width quota : ℕ} {R₀ Z₀ : Finset I}
    {result : Journal X (Receiver X I K ln.Queue) I K}
    {ans₀ : Arrival X I K ln.Queue} {rs₀ : List (Arrival X I K ln.Queue)}
    {first last : ln.Queue} {out₀ out₁ : List (Reply I K)}
    {strip : Sheet lower.stack} {out : Ending D ln} {loads : List Census}
theorem tail_run {a : Assembly I Q} {l : Sheet (mount p r a).stack}
    (h : Scalar.Causal (mount p r a).stack (mount p r a).init xs win bill l) :
    ∃ ys b, Scalar.Causal a.stack a.init ys win b l.2 ∧ b.full ≤ bill.full := by
  obtain ⟨ys,_,b,_,t,rfl⟩ := h
  exact ⟨ys,b,t,Nat.le_add_left ..⟩

def bottomPrice (w : Zone I X K) {q : Room w.plan.slot} (μ : List X) :
    {L : Finset I} → {hs : List (Finset I)} → (v : TrackList w q L hs) →
    Sheet (train w μ v).stack → ℕ
  | _,_,.last _ _,s => (s.1.1.map (extra w.plan.row w.sources)).sum
  | _,_,.next b v,s => bottomPrice w μ v (portion b μ (train w μ v) s).2

theorem bottom_allow (w : Zone I X K) {q : Room w.plan.slot}
    (v : TrackList w q L hs) {ys : List (Mail X I K)} {s : Sheet (train w μ v).stack}
    (h : Scalar.Causal (train w μ v).stack (train w μ v).init ys win bill s) :
    bottomPrice w μ v s ≤ bill.full * sourceRate q := by
  induction v generalizing ys bill with
  | last L a =>
    obtain ⟨_,_,_,u,_,rfl⟩ := h
    have k := terminal_allow a u
    exact le_trans ((Nat.le_add_right _ _).trans k) (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  | next b v ih =>
    obtain ⟨_,_,h,a₁⟩ := tail_run h
    obtain ⟨_,_,h,a₂⟩ := tail_run h
    obtain ⟨_,_,h,a₃⟩ := tail_run h
    obtain ⟨_,_,h,a₄⟩ := tail_run h
    obtain ⟨_,_,h,a₅⟩ := tail_run h
    obtain ⟨_,_,h,a₆⟩ := tail_run h
    obtain ⟨_,_,h,a₇⟩ := tail_run h
    exact (ih h).trans (Nat.mul_le_mul_right _ (by omega))

theorem engine_bottom (g : Pilot w rq hs) {s : Sheet (engine μ g D).stack}
    (h : Scalar.Causal (engine μ g D).stack (engine μ g D).init bids win bill s) :
    bottomPrice w μ g.body s.2.2 ≤ bill.full * sourceRate rq := by
  obtain ⟨_,_,h,a₁⟩ := tail_run h
  obtain ⟨_,_,h,a₂⟩ := tail_run h
  exact (bottom_allow _ _ h).trans (Nat.mul_le_mul_right _ (a₂.trans a₁))

end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

