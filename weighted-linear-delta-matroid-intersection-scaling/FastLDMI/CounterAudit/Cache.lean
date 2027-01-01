import FastLDMI.CounterAudit.Sweep
import FastLDMI.Global.Cache.Menu
import FastLDMI.Global.Cache.Basis

/-! Run the forward counter for both cache and board reconstruction and for the dyadic tag loop. -/

namespace FastLDMI.CounterAudit
open LDMI Steps
open MM (Result)
open scoped Matrix

noncomputable section
variable {V U W R T I K A B : Type}

open Global Pulse

private def enter (p : Pulse A) (g : A → Result B) : Result B :=
  let q := g p.val
  ⟨q.value,p.time+1+q.cost⟩

private def leave (p : Result A) (g : A → Pulse B) : Result B :=
  let q := g p.value
  ⟨q.val,p.cost+1+q.time⟩

def tags (b : ℕ) : Result (List Delivery.Tag) :=
  enter (Pulse.join 1 ([] : List Delivery.Tag)) fun s =>
  leave (sweep (@Cache.SizePlan.shift b) b le_rfl 0 s) Pulse.snd

theorem tags_ok (b : ℕ) :
    tags b = ⟨(Cache.SizePlan.tags b).val,(Cache.SizePlan.tags b).time⟩ := by
  simp only [tags,enter,leave,sweep_ok]
  rfl

variable [DecidableEq V] [Field K] {k : ℕ}

def restore (v : Axis V) (s : Fin k → Unroll.Event V K)
    (L : Matrix V V K) (Y : Matrix (Fin k) V K) (g : Former.Log V K k → Pulse A) :
    Result A :=
  enter (tab v (read L)) fun m =>
  enter (tab (Redo.slots k) (read Y)) fun f =>
  enter (Pulse.join m f) fun z =>
  leave (sweep (Former.record v s Y) k le_rfl 0 z) g

theorem recover_ok (v : Axis V) (s : Fin k → Unroll.Event V K)
    (L : Matrix V V K) (Y : Matrix (Fin k) V K) :
    let p := Former.recover v s L Y
    restore v s L Y (fun y => Pulse.snd y >>= fun t => ref (Matrix.of t)) =
      ⟨p.val,p.time⟩ := by
  simp only [restore,enter,leave,sweep_ok]
  rfl

theorem recombine_ok (v : Axis V) (s : Fin k → Unroll.Event V K)
    (L : Matrix V V K) (Y : Matrix (Fin k) V K) :
    let p := Cache.recombine v s L Y
    restore v s L Y (fun y => Pulse.fst y >>= fun t => ref (Matrix.of t)) =
      ⟨p.val,p.time⟩ := by
  simp only [restore,enter,leave,sweep_ok]
  rfl

end
end FastLDMI.CounterAudit
