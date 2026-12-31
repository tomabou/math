import Rank2.UniformForest.Ruling
import Rank2.UniformForest.Next

/-! Installation after a successful screen. The physical output data
are the row headers, notes and protected row and column numbers. -/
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

def Opposed (Y : Memory m p) :=
  ∀ i, Y.forest.inPivot i = (atRoot Y i, opposite (Y.forest.outPivot i).2)

structure BerthData (m p : ℕ) where
  state : State m p
  spots : Activation.Spots m p
  pins : Guard (Pointers state.model.forest.active p)
  valid : spots.Model pins.spec
  opposed : Opposed state.model

namespace BerthData

noncomputable def view (u : BerthData m p) : Berth m p :=
  ⟨u.state.model,u.pins.spec⟩

@[macro_inline] def pack (a : State m p) (x : Activation.Spots m p)
    (v : Berth m p) (he : a.model = v.state) (hv : x.Model v.pins) (hp : Opposed v.state) :
    BerthData m p where
  state := a
  spots := x
  pins := Guard.wrap (show Pointers a.model.forest.active p by rw [he];exact v.pins)
  valid := by
    rw [Guard.spec_wrap]
    cases v with
    | mk y s =>
      change a.model = y at he
      subst y
      exact hv
  opposed := he.symm ▸ hp

theorem view_pack (a : State m p) (x : Activation.Spots m p)
    (v : Berth m p) (he : a.model = v.state) (hv : x.Model v.pins) (hp : Opposed v.state) :
    (pack a x v he hv hp).view = v := by
  cases v with
  | mk y s =>
    change a.model = y at he
    subst y
    unfold pack view
    simp only [Guard.spec_wrap]
    rfl

end BerthData

def blocked (u : Mail m p) :=
  fill (fun i => Run.step (u.inner.get i).isSome 8)

open scoped Classical in
theorem blocked_ok (hu : Holds J u) :
    Post (blocked u) (fillW m 8) 0 (Named Y J.frozen) := by
  refine (fill_ok (f:=fun i => Run.step (u.inner.get i).isSome 8)
    (w:=8) (b:=0) (P:=fun i t => t=(u.inner.get i).isSome)
    (fun _ => ⟨rfl,le_rfl,le_rfl⟩)).imp ?_
  intro t ht i
  rw [ht,Journal.frozen]
  by_cases hi : i ∈ J.inner
  · obtain ⟨z,hz,_⟩ := hu.inner ⟨i,hi⟩
    rw [show u.inner.get (UniformForest.atRoot Y i) = some z from hz,decide_eq_true hi]
    rfl
  · simp [hu.free i hi,hi]

variable (hu : Holds J u) (packet : Packet law s f) (reply : Ruling packet.shape.draft)
include hu

@[macro_inline] def feedback (u : Mail m p) (packet : Packet law s f) (reply : Ruling packet.shape.draft) :
    Feedback m p :=
  ⟨packet.update.fresh.live,(blocked u).val,reply.issued,packet.scan.pin⟩

theorem fed : (feedback u packet reply).Correct reply.view packet.shape.a :=
  ⟨packet.update.ok.live,(blocked_ok hu).val,reply.filed,packet.scan.pinned⟩

end Exterior
end Rank2.UniformForest
