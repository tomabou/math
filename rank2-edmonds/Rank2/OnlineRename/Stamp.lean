import Rank2.OnlineRename.Index

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineRename
open Online Online.Ordinal
open Forest Forest.Epoch UniformForest OnlineFrame OnlineStrips
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t v u : ℕ} {s : Lane m p} {Y : Memory m p}
    {e : I → Line m} {r : Registers A s d n} {W : Support m}
    {key : Address I}

open Forest.Space Forest.Canvas UniformForest.Queue
open Rank2.Forest.Frame
variable {l : Stand A W e}

@[macro_inline] def real (q : I ≃ J) {L : Labels I T} :
    RealSlot L ≃ RealSlot (Padding.remap q L) :=
  q.subtypeEquiv (by
    intro i
    simp only [Padding.remap,Equiv.symm_apply_apply]
    cases L i <;> simp)

theorem pos_real (q : I ≃ J) {L : Labels I T} (i : RealSlot L) :
    Frame.pos (Padding.remap q L) (real q i) = Frame.pos L i := by
  apply Sum.inl.inj (β:=J)
  rw [← label_pos]
  change Sum.map id q (L (q.symm (q i.val))) = _
  rw [Equiv.symm_apply_apply,label_pos L i]
  rfl

@[macro_inline] def slot (q : J ≃ I) {E : Support m} {e : I → Line m} :
    Space.Slots E e ≃ Space.Slots E (e ∘ q) :=
  (q.subtypeEquivOfSubtype (p:=fun i => Space.block E (e i) = true)).symm

@[macro_inline] def header (q : J ≃ I) (u : Header l c b) :
    Header (Rename.stand q l) c b :=
  let f := slot (e:=e) (E:=W) q
  ⟨fun i => Sum.map id f (u.value (f.symm i)),
    congrArg (Padding.remap f) u.correct,
    fun i j => u.input.left (f.symm i) (f.symm j),
    fun i j => u.input.rows (f.symm i) j⟩

variable [Fintype I] [Fintype J] {v : Curtain Y e}

@[macro_inline] def stamp (q : J ≃ I) {r : Queue.Ref Y} (u : OnlineCache.Stamp v r) :
    OnlineCache.Stamp (Rename.cover q v) r := by
  let f := slot q (E:=Y.forest.set r.idx) (e:=e)
  let b := real f (L:=(v.panels r.idx).labels)
  refine ⟨⟨u.order.size,b ∘ u.order.get⟩,⟨?_,b.surjective.comp u.sorted.onto⟩,
    u.value ∘ b.symm,?_⟩
  · intro i j hij
    change columnKey (e (q (q.symm (u.order.get i).val.val))) <
      columnKey (e (q (q.symm (u.order.get j).val.val)))
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact u.sorted.strict hij
  intro i
  obtain ⟨j,rfl⟩ := b.surjective i
  exact (congrArg u.value (b.symm_apply_apply j)).trans ((u.correct j).trans (pos_real f j).symm)

end Rank2.OnlineRename

