import Rank2.UniformForest.Side
import Rank2.UniformForest.InteriorSeats
import Rank2.OnlineMicro.Attempt

/-! Generate only the visited prefix of each exterior search. The
three positions of a vertex and the choices at one position have
fixed sizes, independent of the number of vertices. -/
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}


open Forest.Micro Queue

namespace Lists
variable {α β γ : Type}

def block (s : Stream α) (l : List β) (f : α → β → γ) : Stream γ :=
  let t := s.plane ⟨_,l.get⟩
  ⟨_,fun i => f (t.get i).1 (t.get i).2⟩

theorem block_items (s : Stream α) (l : List β) (f : α → β → γ) :
    (block s l f).items = s.items.flatMap (fun i => l.map (f i)) := by
  let t := s.plane ⟨_,l.get⟩
  change List.ofFn (Function.uncurry f ∘ t.get) = _
  rw [← List.map_ofFn]
  change List.map _ t.items = _
  rw [show t.items = s.items ×ˢ l from by
    rw [show t = s.plane ⟨_,l.get⟩ from rfl,Stream.items_plane]
    exact congrArg (fun u => s.items ×ˢ u) (List.ofFn_get l)]
  change List.map _ (List.flatMap _ s.items) = _
  rw [List.map_flatMap]
  simp only [List.map_map]
  rfl

def patches (r : Road m) (f : Fin m → Fin m) :=
  block (names r) [0,1,2] fun i t =>
    if t=0 then (i,i) else if t=1 then (f i,i) else (i,f i)

def vacant (α : Type) : Stream α := ⟨0,Fin.elim0⟩

@[macro_inline] def walk (l : Layout Y) (o : Ref Y) (i j : Fin m) :
    Stream (Face m) :=
  if l.area o j then vacant _ else
  block (patches (l.road o) (fun x => (l.physical.read x).parent))
    options fun v a => ⟨i,j,v.1,v.2,a.1,a.2.1,a.2.2.1,a.2.2.2⟩

theorem patches_eq (l : Layout Y) (o : Ref Y) :
    (patches (l.road o) (fun x => (l.physical.read x).parent)).items =
      sites (Y.forest.tree o.idx) := by
  rw [patches,block_items,listed (l.fits o),sites]
  refine List.flatMap_congr ?_
  intro i hi
  have hx := (Finset.mem_filter.mp (mem_ordered.mp hi)).2
  simp only [l.valid.parent,Y.cover.parent_on _ _ hx]
  rfl

theorem walk_eq (l : Layout Y) (o : Ref Y) (i j : Fin m) :
    (walk l o i j).items = side (Y.forest.tree o.idx) i j := by
  rw [walk,l.contains,side]
  split
  · simp [vacant,Stream.items]
  rw [block_items,patches_eq]

end Lists
end Rank2.UniformForest.Interior
