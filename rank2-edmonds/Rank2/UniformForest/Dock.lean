import Rank2.UniformForest.BerthData

/-! The complete state transition after an answered flight. -/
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
open Screening

theorem prepared_roots (H : Draft.Shape J) (r : H.draft.Report) :
    Opposed (Rebuild.land H r).state := by
  intro i
  have ht : ∀ a : Fin 2, a = opposite (opposite a) := by decide
  exact Prod.ext rfl (ht _)

@[macro_inline] def dock (hd : Describes D Y) (hu : Holds J u)
    (packet : Packet law s f) (reply : Ruling packet.shape.draft) :
    Run (BerthData m p) :=
  let h := fed hu packet reply
  let a := State.next D packet.notes (feedback u packet reply) packet.scan.frames.val
    hd packet.data h packet.scan.decoded
  let ha := State.next_ok hd packet.data h packet.scan.decoded
  ⟨BerthData.pack a.val packet.update.fresh.cells (Rebuild.land packet.shape reply.view)
      ha.val packet.update.ok.cells (prepared_roots packet.shape reply.view),
    (blocked u).work + a.work + 20,max (blocked u).peak a.peak⟩

theorem docked (hd : Describes D Y) (hu : Holds J u)
    (packet : Packet law s f) (reply : Ruling packet.shape.draft) :
    Post (dock hd hu packet reply) (350*m+360) 0 (fun a =>
      a.view = Rebuild.land packet.shape reply.view) := by
  have ht := State.next_ok hd packet.data (fed hu packet reply) packet.scan.decoded
  have hb := blocked_ok hu
  exact ⟨BerthData.view_pack _ _ _ ht.val packet.update.ok.cells (prepared_roots packet.shape reply.view),
    (Nat.add_le_add_right (Nat.add_le_add hb.work ht.work) 20).trans
      (by unfold fillW;omega),max_le hb.peak ht.peak⟩

end Exterior
end Rank2.UniformForest
