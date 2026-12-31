import Rank2.UniformForest.InboxRoutes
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


theorem fixed (o : Report Y) (u : Ref Y) :
    o.interior.chosen.get u.root = true ↔ u.idx ∈ o.view.reply.chosen := by
  rw [u.ok]
  exact o.interior.listed _

@[macro_inline] def pick (l : Layout Y) (o : Report Y) (i : Fin m) :
    Option (Participant o) :=
  if hi : l.occupied i then
    let r := l.ofRoot i hi
    if ht : o.interior.chosen.get r.root then
      some ⟨r,(fixed o r).mp ht⟩
    else none
  else none

theorem picked (l : Layout Y) (o : Report Y) (i : Chosen o) :
    ∃ j : Participant o, pick l o (atRoot Y i.val) = some j ∧ which j = i := by
  let r := l.ofRoot _ (l.here i.val)
  have ht : r.idx ∈ o.view.reply.chosen := (l.taken i.val).symm ▸ i.property
  refine ⟨⟨r,ht⟩,?_,Subtype.ext (l.taken _)⟩
  rw [pick,dite_eq_left (l.here i.val)]
  dsimp only
  exact dite_eq_left ((fixed o r).mpr ht)

theorem missed (l : Layout Y) (o : Report Y)
    (i : Y.nodes) (hi : i ∉ o.view.reply.chosen) :
    pick l o (atRoot Y i) = none := by
  rw [pick,dite_eq_left (l.here i)]
  dsimp only
  apply dite_eq_right
  intro hh
  have ht := (fixed o (l.ofRoot _ (l.here i))).mp hh
  rw [l.taken] at ht
  exact hi ht

@[macro_inline] def localPin (l : Layout Y) (t : Ticket o) (j : Participant o)
    (i : Fin m) : Fin 2 :=
  (Eq.mp (adapt (l.fits j.val) (fun k _ _ =>
    ULift.{1} (Inner.Defect k → Fin 2)))
    ⟨fun z => Trail.Fixed.pin (l.fits j.val) (l.area j.val)
      (funext (l.contains j.val)) z i⟩).down (t.proposal.long.record j)

theorem localPin_eq (l : Layout Y) (t : Ticket o) (j : Participant o)
    (i : Fin m) :
    localPin l t j i = (t.proposal.long.record j).pins (Component.points_cover _) i := by
  let F := fun (k : ℕ) (σ : Fin k ↪ Fin m) (e : Covers σ (Y.forest.set j.val.idx)) =>
    ULift.up.{1} (fun z : Inner.Defect k => z.pins e i)
  have aux : ∀ {k n} (s : k=n) {z : Fin k ↪ Fin m} {x : Fin n ↪ Fin m}
      (h₀ : ∀ a, z a = x (Fin.cast s a)) (a : Covers z (Y.forest.set j.val.idx)) (b : Covers x (Y.forest.set j.val.idx))
      (h : ULift.{1} (Inner.Defect k → Fin 2) = ULift.{1} (Inner.Defect n → Fin 2)),
      Eq.mp h (F k z a) = F n x b := by
    rintro k _ rfl z x h₀ a b h
    have hh : z=x := Function.Embedding.ext h₀
    subst x
    rfl
  simp only [localPin,Trail.Fixed.pin_eq]
  exact congrArg (fun g : ULift.{1} (Inner.Defect (count (Y.forest.set j.val.idx)) → Fin 2) => g.down (t.proposal.long.record j)) (aux (l.fits j.val).card (l.fits j.val).atIndex
    (covers (l.fits j.val)) (Component.points_cover _) (adapt (l.fits j.val) (fun k _ _ =>
    ULift.{1} (Inner.Defect k → Fin 2))))
end Inbox
end Rank2.UniformForest.Interior
