import Rank2.OnlinePhase.Still

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePhase
open Online Online.Ordinal
open Forest Forest.Epoch Forest.Epoch.Loop UniformForest OnlineAssets OnlineSchedule
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s p t v l u r : ℕ} {f : Rates} {j : Design m n p} {U : Assets f d m p}


open Station OnlineLocal.StationRun

variable {j₀ : Design m 0 p} {Y Z : Memory m p}

abbrev Incoming (m p : ℕ) (K : Type) :=
  Reply (End (m:=m) (p:=p) 0) (Option.map UniformForest.State.model) K

abbrev Outgoing (m p : ℕ) (K : Type) :=
  Reply (fun _ : Memory m p => Station.Chart m p) UniformForest.State.model K

def decideOutcome (u : UniformForest.State m p) (x : Storage (Station.Input d m p) K) :
    Incoming m p K → Outgoing m p K
  | some ⟨some v,y⟩ => some ⟨v,(y.1.2.1,y.1.2.2,y.2)⟩
  | _ => some ⟨u,x.2⟩

@[macro_inline] def station (u : UniformForest.State m p)
    (e : FF' (attempt u.model U j₀) (Option.map UniformForest.State.model) c b) :
    FF' (run (worker U j₀) u.model) UniformForest.State.model c (b+1) where
  run h x :=
    let r := e.run h x
    ⟨decideOutcome u x r.val,r.work+64,r.peak⟩
  ok := by
    intro K _ _ N h x y hx
    cases e.ok h hx with
    | fail hv ht hp =>
      refine .send (z:=u) (v:=x.2) ?_ (escaped ht) (hx.2.mono (Nat.le_add_right ..))
        (hp.charge (by decide))
      simp only [hv,decideOutcome]
    | @send w i v y' hv ht hy hp =>
      cases i with
      | none =>
        refine .send (z:=u) (v:=x.2) ?_ (unchanged ht) (hx.2.mono (Nat.le_add_right ..))
          (hp.charge (by decide))
        simp only [hv,decideOutcome]
      | some v' =>
        refine .send (z:=v') (v:=(v.1.2.1,v.1.2.2,v.2)) ?_ (updated (Z:=v'.model) ht)
          ⟨hy.1.2.1,hy.1.2.2,hy.2⟩ (hp.charge (by decide))
        simp only [hv,decideOutcome]
  same := by
    intro K _ _ h g x
    exact ⟨congrArg (decideOutcome u x) (e.same h g x).1,congrArg (·+64) (e.same h g x).2⟩

def receive (d m p : ℕ) : EC (Still.receive d m p) 2048 128 := by
  unfold Still.receive;emit_ec

@[macro_inline] def still (e : Begin U j₀ c b) (hc : 2048 ≤ c) :
    Works (worker U j₀) c (b+200) :=
  fun u => (station u (j₀:=j₀) (U:=U) <| FF'.after
    ((receive d m p).mono hc le_rfl) (e u)).pad (by omega)

end Rank2.OnlinePhase

