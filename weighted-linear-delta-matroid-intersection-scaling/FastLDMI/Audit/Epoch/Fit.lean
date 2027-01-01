import FastLDMI.Audit.Epoch.Tile

/-! The compiler uses exactly the certified diagonal bands. Root
controllers have an empty tile, and every layer starts with empty stock. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
open Finset LDMI Micro Arms.Dag Spool Control Lite Lite.Station
noncomputable section

variable {I X K D P Q R J : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {C E F G L : Finset I} {A : I → I → K}
    {p : Driver I P Q R} {s : R} {g : P → R} {e : Pulse I Q} {k : Controller w p}
    {v : Tower I Q J} {τ : Tower I P R} {μ : List X} {hs : List (Finset I)}
    {n m t W cap fuel batch lim : ℕ} {xs : List P} {recpt : Receipt I K D Q}

variable {r : LocalData I K} {T : Finset I} {width depth height : ℕ}

def Fitted (r : LocalData I K) : {P R : Type} → {τ : Tower I P R} →
    Script X K D W τ → Prop
  | _,_,_,.finish => True
  | _,_,_,.layer (w:=w) _ _ _ d => Local r w ∧ w.stock = ∅ ∧ Fitted r d

theorem fit_segment (e : w.size ≤ W) (u : w.stock = ∅) (h : Local r w)
    {a : Assembly I (Mail X I K)} {d : Script X K D W a.stack}
    (v : Fitted r d) : Fitted r (scriptSegment w e μ a d) :=
  ⟨h,u,h,u,h,u,h,u,h,u,h,u,h,u,v⟩

theorem fit_line (h : w.H = ∅) (u : w.stock = ∅) (p : 0 < width)
    (v : accurate w.matrix T width height r) (back : w.backend = .delayed (hotTile p v))
    (covers : ∀ H ∈ hs, H ∈ Bank.rows T width depth) (L : Finset I) (D : Type) :
    Fitted r (scriptLine (D:=D) w μ L hs) := by
  induction hs generalizing L with
  | nil => exact ⟨Local.base h r,u,trivial⟩
  | cons H hs ih =>
    exact fit_segment (w:=(w.atLive L).slab H) le_rfl u
      (Local.band p v back (covers H (by simp)))
      (ih (fun _ g => covers _ (List.mem_cons_of_mem _ g)) _)

theorem fit_stack (h : w.H = ∅) (u : w.stock = ∅) (p : 0 < width)
    (v : accurate w.matrix T width height r) (back : w.backend = .delayed (hotTile p v))
    (depth : ℕ) (D : Type) : Fitted r (stackCode w μ (Bank.rows T width depth) D) :=
  ⟨Local.base h r,u,Local.base h r,u,fit_line h u p v back (fun _ i => i) w.live D⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
