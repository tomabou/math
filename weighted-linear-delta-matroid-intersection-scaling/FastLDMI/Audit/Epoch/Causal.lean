import FastLDMI.Audit.Epoch.Playback
import FastLDMI.Audit.Epoch.Fit

/-! A physical log runs the resident controllers, with the same
causal matching of producer and consumer streams as the source script. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
open Finset LDMI Micro Arms.Dag Spool Control Lite Lite.Station
noncomputable section

variable {I X K D P Q R J : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {C E F G L : Finset I} {A : I → I → K}
    {p : Driver I P Q R} {s : R} {g : P → R} {e : Pulse I Q} {k : Controller w p}
    {v : Tower I Q J} {τ : Tower I P R} {μ : List X} {hs : List (Finset I)}
    {n m t W cap fuel batch lim : ℕ} {xs : List P} {recpt : Receipt I K D Q}

variable {r : LocalData I K} {M : I → I → K} {c : Script X K D W τ}
    {a : Signal I P} {net : Network A c a}
    {ys : List Q} {win : Bool} {j : Spool.Bill I} {z : Tags τ}
    {ts : List (Tag I)} {log : Sheet τ}

def emitted : List (StageEvent I P Q R) → List Q
  | [] => []
  | .receive _ _::l => emitted l
  | .send _ e::l => e.message.toList ++ emitted l

omit [Fintype I] in
theorem log_shape {events : List (StageEvent I P Q R)} {last : Option R}
    (h : Log p s xs ys win j events last) : ys = emitted events ∧ win = last.isNone := by
  induction h with
  | wait => exact ⟨rfl,rfl⟩
  | receive _ _ ih => exact ih
  | send _ _ ih => exact ⟨by rw [emitted,ih.1],ih.2⟩
  | hit _ e => exact ⟨by rw [emitted,e];rfl,rfl⟩

def PhysicalLog (r : LocalData I K) (M : I → I → K) :
    {P R : Type} → {τ : Tower I P R} → Script X K D W τ →
    R → List P → Bool → Sheet τ → Prop
  | _,_,_,.finish,s,xs,win,_ => ∃ j : Spool.Bill I, EndTrace s xs win j
  | _,_,_,.layer _ _ k child,s,xs,win,log =>
    ∃ ys j, Log (actual r M k) s.1 xs ys win j log.1.1 log.1.2 ∧
      PhysicalLog r M child s.2 ys win log.2

def playbackPrice (r : LocalData I K) (M : I → I → K) :
    {P R : Type} → {τ : Tower I P R} → Script X K D W τ → Sheet τ → ℕ
  | _,_,_,.finish,_ => offload
  | _,_,_,.layer _ _ k child,l => prepareStage + replayLine r M k l.1 + playbackPrice r M child l.2

theorem playback (h : Recorded C net s z xs ts log)
    (v : Causal τ s xs win j log) (fit : Fitted r c)
    (served : ∀ i ∈ C, M i = A i) :
    PhysicalLog r M c s xs win log ∧ playbackPrice r M c log = scriptPrice c log := by
  induction net generalizing win j ts with
  | endpt => exact ⟨⟨_,v⟩,rfl⟩
  | layer e f n ih =>
    rw [Causal] at v
    rw [Recorded] at h
    obtain ⟨_,_,_,l,d,_⟩ := v
    obtain ⟨_,_,a,b⟩ := h
    have same := served
    rw [←e] at same
    obtain ⟨_,q⟩ := a.actual fit.1 fit.2.1 same
    obtain ⟨rfl,rfl⟩ := log_shape l
    have z := (log_shape q).1
    rw [z] at b q
    obtain ⟨u,w₀⟩ := ih b d fit.2.2
    refine ⟨⟨_,_,q,u⟩,?_⟩
    rw [playbackPrice,scriptPrice,w₀]
    have y := a.metered fit.1 fit.2.1 same
    simp only [Prod.eta] at y
    rw [y]

def ReplayOn (r : LocalData I K) (M : I → I → K) (c : Script X K D W τ)
    (s : R) (xs : List P) (win : Bool) (out : MM.Result (Sheet τ)) :=
  PhysicalLog r M c s xs win out.value ∧ out.cost = playbackPrice r M c out.value

theorem recorded_execution {out : MM.Result (Sheet τ)}
    (h : Recorded C net s z xs ts out.value) (v : Replay c s xs win out)
    (fit : Fitted r c) (served : ∀ i ∈ C, M i = A i) :
    ReplayOn r M c s xs win out := by
  obtain ⟨_,l,e⟩ := v
  obtain ⟨x,y⟩ := playback h l fit served
  exact ⟨x,e.trans y.symm⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
