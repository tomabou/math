import Rank2.UniformForest.InteriorFaces
import Rank2.UniformForest.CatalogSelect

set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open Queue Forest.Micro
namespace Lists

variable {l : Layout Y} {v : Vote m p}

def offsets : Stream Choice := ⟨_,choices.get⟩

theorem offsets_eq : offsets.items = choices := List.ofFn_get _

@[macro_inline] def wake (hd : 15 ≤ d) (z : EC Z c t) (v : Reader q c t)
    (i : Line m) (e : Badge m p) (hc : 65536+4*t ≤ c) :
    FF (e.wake hd Z q i) c 2 := by
  unfold Badge.wake
  rw [←offsets_eq]
  exact offsets.choose
    (fun k => OnlineMicro.attemptEC hd z v (awaken i e.c e.i e.j k) hc)
    (by omega)

@[macro_inline] def expose (hd : 15 ≤ d) (z : EC Z c t) (v : Reader q c t)
    (l : Layout Y) (o : Ref Y) (e : Badge m p) (hc : 65536+4*t ≤ c) :
    FF (e.expose hd Z q (Y.forest.tree o.idx)) c 2 := by
  unfold Badge.expose
  rw [←walk_eq l o,←walk_eq l o,←Stream.items_add]
  exact Stream.choose _
    (fun u => OnlineMicro.attemptEC hd z v (Face.request Board.live e.c u) hc)
    (by omega)

structure Replies (Y : Memory m p) (g : Vote m p) where
  openers : Jobs.Batch (focal (g.view Y).starts) Choice
  faces : Jobs.Batch (position Y (g.view Y).outside) (Face m)

noncomputable def Replies.answer (x : Replies Y v) : (v.view Y).Answers :=
  ⟨x.openers.val,x.faces.val⟩

abbrev columnW (m : ℕ) := m*(2+2+1)+51*m+16
abbrev shortW (m : ℕ) := columnW m+(columnW m+2+1)+1

@[macro_inline] def respond (hd : 15 ≤ d) (z : EC Z c t) (v : Reader q c t)
    (l : Layout Y) (g : Vote m p) (hc : 65536+4*t ≤ c) :
    FF' ((g.view Y).respond hd Z q) (Replies.answer (Y:=Y) (v:=g)) c (shortW m) := by
  unfold Ballot.respond
  refine ((starts Y g).sweep (G:=fun i =>
    ((g.view Y).second i).pair.wake hd Z q ((g.view Y).vertex i))
    (fun i => wake hd z v (i.val,(entry (Y:=Y) g i).coord) (entry (Y:=Y) g i).pair hc)).bind ?_
  intro x
  refine ((outside l g).sweep (G:=fun i =>
    ((g.view Y).third i).pair.expose hd Z q (Y.forest.tree i.val)) (b:=2) ?_).bind (b':=2) ?_
  · intro i
    exact (expose hd z v l i.val (ray g i).pair hc).relabel (by rw [ray_ok];rfl)
  exact fun y => FF'.label (view:=Replies.answer) ⟨x,y⟩

end Lists
end Rank2.UniformForest.Interior
