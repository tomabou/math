import Rank2.Forest.RebuildShape
import Rank2.Forest.Paid
import Rank2.Forest.Flight

/-! Discrete state and guarantees on closing a movement.
All quantities used to charge the movement are recovered from the
entry and exit labels. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Charge Rebuild

structure Berth (m p : ℕ) where
  state : Memory m p
  pins : Pointers state.forest.active p

variable {m p c : ℕ} {K : Type} [Field K] {g : Gauge K}
    {Y : Memory m p} {J : Journal Y} {H : Draft.Shape J} {r : H.draft.Report}
    {C D : Mid m K} {R W : EntryTable m p K} {v v₀ : Probe p K}
    {t : Expansion.Columns m p K} {B : Berth m p}

structure Berth.Safe (B : Berth m p) (g : Gauge K) (c : ℕ) (C : Mid m K)
    (R : EntryTable m p K) (v : Probe p K) : Prop where
  prepared : B.state.Prepared C R v
  canonical : B.state.Canonical (R*v)
  probe : Small g (B.state.allowance c) v
  pointers : B.pins.Valid R

structure Berth.Paid (J : Journal Y) (g : Gauge K) (c : ℕ) (C : Mid m K)
    (R : EntryTable m p K) (B : Berth m p) (t : Expansion.Columns m p K) : Prop where
  safe : B.Safe g c C R t.1
  current : Current g c R t.1 t
  inside : Inside Y.forest.active B.state.forest.active
  decreases : B.state.potential ≤ Y.potential
  size : J.size ≤ drop Y B.state

namespace Rebuild

def land (H : Draft.Shape J) (r : H.draft.Report) : Berth m p :=
  ⟨Draft.contract r H.a,H.spot⟩

theorem Shaped.paid (ht : Shaped g c C R H t) (hj : J.Valid C R v v₀)
    (hr : H.draft.Screened C R t.1 r) :
    (land H r).Paid J g c C R t :=
  ⟨⟨hr.prepared ht.ready.correct ht.ready.pivot,ht.ready.pivot.canonical r,
    ht.probe,ht.ready.persistent⟩,ht.column,H.draft.extendsOld,
    (Draft.account r H.a).decreases,ht.ready.correct.payment hj r H.a⟩

variable {e : Flight Y} {l : List (Circuit.Test (Circuit.Key m (Channel p) Unit))}

theorem Shaped.bond {T : Draft.Shape e.ledger} {y : T.draft.Report}
    (ht : Shaped g c D W T t) (hw : e.Movement C D R W v v₀ l)
    (hy : Y.Compatible D W v) (hr : T.draft.Screened D W t.1 y) :
    Bond (Z := (land T y).state) T.draft.home e.changes C D (R*v) (W*Matrix.of t.1) :=
  hr.bond ht.ready.correct ht.ready.pivot hy hw.stable

theorem Shaped.cost {T : Draft.Shape e.ledger} {y : T.draft.Report}
    (ht : Shaped g c D W T t) (hw : e.Movement C D R W v v₀ l)
    (he : e.scale ≤ 24240*e.ledger.size) :
    e.scale ≤ 24240*drop Y (land T y).state :=
  he.trans (Nat.mul_le_mul_left _ (ht.ready.correct.payment hw.recorded y T.a))

end Rebuild
end Rank2.Forest
