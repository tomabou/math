import Rank2.UniformForest.InboxPins
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open Queue UniformDense
open scoped Classical

namespace Inbox
variable {D : Support m} {l : Layout Y} {o : Report Y} {r₀ : Ref Y}
    {x : Pointers Y.forest.active p} {t : Ticket o}
    {v : Vote m p}
    {n₀ : Notes m p}


variable {z : Vector (Fin 2) m}
@[macro_inline] def branch (l : Layout Y) (j : Ref Y) (z : Vector (Fin 2) m) : Branch m :=
  ⟨l.physical,l.grouped,j.root,z⟩

@[macro_inline] def atPoint (hr : r.Fits B) (i : Fin (count B)) :=
  r.point ⟨i.val,i.isLt.trans_le hr.card.ge⟩

theorem atPoint_eq (hr : r.Fits B) (i : Fin (count B)) :
    atPoint hr i = Component.points B i := Trail.slot_eq hr i

@[macro_inline] def lock (l : Layout Y) (t : Ticket o) (j : Participant o)
    (v : Pins x) (z : Vector (Fin 2) m) : Receipt m p :=
  let d := t.proposal.long.record j
  .locked (branch l j.val z) (v.project j.val)
    (atPoint (l.fits j.val) d.i) (atPoint (l.fits j.val) d.j) d.tag

theorem lock_ok (l : Layout Y) (t : Ticket o) (j : Participant o)
    (v : Pins x) (hz : PinSet l t z) :
    Protects ((t.view A).1.long.seal (o.view.columns x) (which j))
      (lock l t j v z) := by
  have hh : (branch l j.val z).Binds (Y.forest.tree j.val.idx)
      ((t.proposal.long.record j).pins (Component.points_cover _)) :=
    ⟨j.val.ok,l.slots,l.fits j.val,fun i hi =>
      (l.valid.parent i).trans (Y.cover.parent_on _ _ hi),pin_ok l t hz j⟩
  erw [lock,atPoint_eq,atPoint_eq]
  rw [Crate.record_eq _ A] at hh ⊢
  rw [v.column_eq j]
  exact ⟨_,rfl,hh⟩

@[macro_inline] def locks (l : Layout Y) (t : Ticket o)
    (v : Pins x) (z : Vector (Fin 2) m) :=
  fill fun i => Run.step ((pick l o i).map fun j => lock l t j v z) 256

theorem locks_ok (l : Layout Y) (t : Ticket o)
    (v : Pins x) (hz : PinSet l t z) (A : Wire) :
    Post (locks l t v z) (fillW m 256) 0 (fun b =>
      (∀ i : Chosen o, ∃ a, b.get (atRoot Y i.val) = some a ∧
        Protects ((t.view A).1.long.seal (o.view.columns x) i) a) ∧
      ∀ i, i ∉ o.view.reply.chosen → b.get (atRoot Y i) = none) := by
  let f := fun i => (pick l o i).map fun j => lock l t j v z
  have hv := fill_ok (P:=fun i y => y=f i) (w:=256) (b:=0)
    (f:=fun i => Run.step (f i) 256) (fun _ => ⟨rfl,le_rfl,le_rfl⟩)
  refine ⟨⟨?_,?_⟩,hv.work,hv.peak⟩
  · intro i
    obtain ⟨j,hj,he⟩ := picked l o i
    refine ⟨lock l t j v z,(hv.val _).trans ?_,he ▸ lock_ok l t j v hz⟩
    simp only [f,hj];rfl
  intro i hi
  refine (hv.val (atRoot Y i)).trans ?_
  simp only [f,missed l o i hi]
  rfl
end Inbox
end Rank2.UniformForest.Interior
