import Rank2.UniformForest.InboxEdges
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


@[macro_inline] def link (l : Layout Y) (t : Ticket o) (b : Signal t) (i : Fin m) :=
  if h : l.occupied i then edge (l.ofRoot i h) t b else none

theorem link_eq (l : Layout Y) (t : Ticket o) (b : Signal t)
    (x : Pointers Y.forest.active p) (A : Wire) (i : (Visit.journal x (t.view A)).outer) :
    link l t b (atRoot Y i.val) = some (Visit.call (t.view A) i) := by
  rw [link,dite_eq_left (l.here i.val)]
  let r := l.ofRoot _ (l.here i.val)
  have hr : r.idx = i.val := l.taken i.val
  have hh : r.idx ∈ Visit.outgoing (t.view A) := hr ▸ i.property
  rw [edge_eq (A:=A) _ _ _ hh]
  exact congrArg (fun j => some (Visit.call (t.view A) j)) (Subtype.ext hr)

theorem link_absent (l : Layout Y) (t : Ticket o) (b : Signal t)
    (x : Pointers Y.forest.active p) (A : Wire)
    (i : Fin m) (hi : i ∉ Set.range (Exterior.slot (Visit.journal x (t.view A)))) :
    link l t b i = none := by
  rw [link]
  split
  · next h => exact edge_none (A:=A) _ _ _ (fun hu =>
      hi ⟨⟨_,hu⟩,(l.ofRoot _ h).ok.symm⟩)
  rfl

@[macro_inline] def routes (l : Layout Y) (t : Ticket o) (b : Signal t) :=
  fill (fun i => Run.step (link l t b i) 384)

theorem routes_ok (l : Layout Y) (t : Ticket o) (b : Signal t)
    (x : Pointers Y.forest.active p) (A : Wire) :
    Post (routes l t b) (fillW m 384) 0
      (Exterior.Packed (Exterior.slot (Visit.journal x (t.view A)))
        (Visit.journal x (t.view A)).test) := by
  have hv := fill_ok (f:=fun i => Run.step (link l t b i) 384)
    (P:=fun i j => j=link l t b i) (w:=384) (b:=0)
    (fun _ => ⟨rfl,le_rfl,le_rfl⟩)
  refine ⟨⟨?_,?_⟩,hv.work,hv.peak⟩
  · exact fun i => (hv.val _).trans (link_eq l t b x A i)
  exact fun i h => (hv.val i).trans (link_absent l t b x A i h)

end Inbox
end Rank2.UniformForest.Interior
