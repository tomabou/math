import Rank2.UniformForest.Dock
import Rank2.UniformForest.Seminar

/-! A full-panel reconstruction. Compose all operations including
the installation of the new forest's physical state. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Exterior

variable {Y : Memory m p} {J : Journal Y} {S : Y.Stamps} {L : Expansion m p}
    {A : Wire} {c d : ℕ} {D : Sheet m}
variable {T : Rebuild.Task A d m p} {G : Rebuild.Kit d m}
    {I : Type} [Fintype I] {f : I → Fin p} {r : Bank A (Line m) I}
    {E : Support m} {s : Pointers E p} {x : Activation.Spots m p}
    {u : Mail m p} {law : Law J}
open Screening Activation

variable {Z : Bank A (Line m) (Fin p)}

@[macro_inline] def pull (z : Inlet id Z c b) :
    Inlet id (Bank.pull (Code.fst (B:=Expansion.Columns m p)) Z)
      (c+32) (1+b+1) :=
  { size := z.size, count := z.count, columns := z.columns, spec := z.spec,
    read := fun i j => (EC.fst.seq (z.read i j)).mono (by omega) le_rfl }

@[macro_inline] def depot (q : Display T.depot c w) :
    Display (T.depot.pull (Code.fst (B:=Expansion.Columns m p)))
      (c+32) (1+w+1) where
  atMask _ _ h := (EC.fst.seq (q.access h)).mono (by omega) le_rfl

def charged (m b w : ℕ) :=
  (1+overhead m b w+2) + (fee m (1+w+1) + (2+(350*m+360)+1)+1)+1

@[macro_inline] def whole (a : Machine G c) (t : Desk T c b)
    (q : Display T.depot c w) (z : Inlet id Z c b)
    (hd : Describes D Y) (law : Law J) (hu : Holds J u) (hc : 256 ≤ c) :
    FF' (Rebuild.full G J T Z) BerthData.view (factor c) (charged m b w) := by
  unfold Rebuild.full
  apply (online a t q z hd (Spots.blank _) law hu hc).retain.bind
    (b':=fee m (1+w+1)+(2+(350*m+360)+1)+1)
  intro packet
  let v := packet.update.fresh
  let ha : Active (A:=Both A (Expansion.Columns m p))
      (H:=packet.shape) (fun _ => Code.get (.seq .snd .snd)) (c+32) 16 := by
    intro _ _ i
    emit_ec
  have hb := t.room
  have hl : ∀ i, v.live.get i = packet.shape.draft.D i := packet.update.ok.live
  have hx : v.cells.Model packet.shape.spot := packet.update.ok.cells
  let e := session ha (Reader.switched t.base) (pull z) (by omega) (by omega)
    hd hx packet.scan.decoded hl (depot q)
  apply (e.mono (le_max_left _ 2049) le_rfl).bind (b':=2+(350*m+360)+1)
  intro reply
  have h := docked hd hu packet reply
  apply FF'.charge (dock hd hu packet reply) (b:=350*m+360)
    ⟨h.work,Nat.eq_zero_of_le_zero h.peak⟩
  rw [← h.val]
  exact FF'.send (view:=BerthData.view) (dock hd hu packet reply).val EC.snd

end Exterior
end Rank2.UniformForest
