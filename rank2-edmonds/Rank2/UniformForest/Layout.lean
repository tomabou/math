import Rank2.UniformForest.Mail
import Rank2.UniformForest.Arrange

/-! Scan interface for the full label update. The runtime inputs and
outputs have no field value and no graph predicate. The whole packet
is optional as far as the proof of rank is concerned. The claims
below describe the concrete executable strengthening. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Forest
variable {Y : Memory m p}

open Forest.Bfs
variable {J : Journal Y} {P : Draft J} {z : P.Report} {a : Fin m → Fin 2}
    {d : Sheet m} {r : P.Nodes} {v : Fin m}

open Circuit
variable {B D W : Support m}
variable {e : Notes m p} {j : Bits m} {S : Y.Stamps} {c : Y.nodes → Bool}
variable {O : Memory m p} {H : Tracks O Y} {T : Finset Y.nodes}
namespace Step

structure Layout (m p : ℕ) where
  heads : Sheet m
  notes : Notes m p

structure Installed (Y : Memory m p) (s : Layout m p) : Prop where
  heads : Describes s.heads Y
  notes : Coded (Y:=Y) Y.stamp s.notes

def save (u : State m p) : Layout m p := ⟨u.saved.data,u.notes⟩

theorem saved (u : State m p) : Installed u.model (save u) :=
  ⟨u.saved.ok,u.coded⟩

@[macro_inline] def restore (s : Layout m p) (hp : Plain Y) (h : Installed Y s) :
    State m p := State.bundle s.heads s.notes hp h.heads h.notes

theorem restored (s : Layout m p) (hp : Plain Y) (h : Installed Y s) :
    (restore s hp h).model = Y := State.model_bundle hp h.heads h.notes

/-- All data known before the terminal-panel test. -/
structure Input (m p : ℕ) where
  origin : Sheet m
  previous : Layout m p
  mail : Mail m p
  banked : Bits m
  changed : Bits m
  join : Bits m
  live : Bits m

structure ScanResult (m p : ℕ) where
  posted : Notes m p
  frozen : Bits m
  frames : Scan.Frames m
  ledger : Before.Plan m

def Canonical (P : Draft J) :=
  P.snapshot.names = inspect (sheet P.legal) ∧
  P.snapshot.index = gather (sheet P.legal) (inspect (sheet P.legal))

theorem canonical_of_read {f : Scan.Frames m} (hf : Scan.Read (sheet P.legal) f)
    (ht : Decoded P f) : Canonical P :=
  ⟨funext fun v => (ht.1 v).symm.trans (hf.ticket v),
    funext fun v => (ht.2 v).symm.trans (hf.advice v)⟩

theorem Canonical.decoded {f : Scan.Frames m} (h : Canonical P)
    (hf : Scan.Read (sheet P.legal) f) : Decoded P f :=
  ⟨fun v => (hf.ticket v).trans (congrFun h.1.symm v),
    fun v => (hf.advice v).trans (congrFun h.2.symm v)⟩

theorem canonical_route {A : Wire} {K : Type} [Field K] [DecidableEq K]
    {x : A K} {h : K → ℕ} (ht : Trace h (Device.route P.legal) x w b
      (.send P.snapshot x)) : Canonical P := by
  classical
  let y := Vector.ofFn (sheet P.legal)
  have hr : Scan.Read (sheet P.legal) (Scan.observe y).val := by
    have he : (fun v => y.get v) = sheet P.legal := by
      funext v
      simp [y,Vector.get]
      rfl
    exact he ▸ (Scan.observe_ok y).val
  obtain ⟨n,_,hs⟩ := Scan.observed h x hr
  let test := fun q : Snapshot P.legal =>
    Code.flag (A:=Both UnitW A) (decide (q = P.snapshot))
  have he := congrArg Run.val ((hs UnitW Flag (.flag false) test ()).symm.trans
    (ht UnitW Flag (.flag false) test ()))
  change decide (hr.exact = P.snapshot) = decide (P.snapshot = P.snapshot) at he
  have hh : hr.exact = P.snapshot := of_decide_eq_true (he.trans (decide_eq_true rfl))
  refine canonical_of_read hr ⟨fun v => ?_,fun v => ?_⟩
  · exact (hr.names v).trans (congrArg (fun r => r.names v) hh)
  · exact (hr.index v).trans (congrArg (fun r => r.index v) hh)

structure Ready (H : Tracks O Y) (T : Finset Y.nodes) (P : Draft J)
    (x : Input m p) : Prop where
  origin : Describes x.origin O
  current : Installed Y x.previous
  posted : ∃ (g : J.Columns) (hc : J.Proper), x.mail.Sent g ∧ J.post hc g = P.S
  banked : ∀ i, x.banked.get (atRoot O i) = true ↔ i ∈ H.banked
  changed : ∀ i, x.changed.get (atRoot Y i) = true ↔ i ∈ T
  join : Named Y P.q x.join
  live : ∀ v, x.live.get v = P.D v
  routed : Canonical P

structure Reached (H : Tracks O Y) (T : Finset Y.nodes) (P : Draft J)
    (t : ScanResult m p) : Prop where
  posted : Coded P.S t.posted
  frozen : Named Y J.frozen t.frozen
  decoded : Decoded P t.frames
  arranged : Before.Arranged H T P t.ledger

end Step
end Rank2.UniformForest
