import Rank2.OnlineSecant.Sweep

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineSecant
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Secant OnlineAssets OnlinePack
open UniformDense (fill Post fill_ok)
open UniformForest
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}
   {G : Node m I} {σ : I ↪ Fin m}

variable {U : Type} {q : Circuit.Reader A (Key m J T)} {q' : Circuit.Reader A (Key m J U)}

@[macro_inline] def indexAt (y : J) (l : UniformForest.Reader q c t)
    (i : Fin m) :
    UniformForest.Marks (Circuit.chooseIndex y q i) id c 1 :=
  UniformForest.Marks.choose 1 0 ((l.slot _).isZero l.room) (by have := l.room;omega)

@[macro_inline] def pinning (y : J) (l : UniformForest.Reader q c t)
    (u : Support m) :
    UniformForest.Marks (Circuit.anchors u y q) id c (m*3+3) := by
  have hv : Jobs.Occupies (Function.Embedding.subtype fun i => u i = true) u := by
    intro i
    exact ⟨fun hi => ⟨⟨i,hi⟩,rfl⟩,by rintro ⟨j,rfl⟩;exact j.property⟩
  unfold Circuit.anchors
  refine (collect (g:=fun i : {i // u i = true} => Circuit.chooseIndex y q i)
    0 (indexAt y l) hv (fun i => rfl)).chain (b':=1) ?_
  intro v
  refine UniformForest.Marks.atom (fun i => if u i then v.get i else 0) ?_ le_rfl
  funext i
  dsimp only [id_eq]
  by_cases h : u i = true <;> simp [h,view]

variable [Address I] [Fintype I] {x : Scene m}
  {Q R : Desk A m (Channel p) Unit (count G.area)}

abbrev Readout (m : ℕ) := Vector (Option (Secant.Choice m)) m

@[macro_inline] def readings (y : Channel p) (l : Station Q c t)
    (r : Station R c t) (h : ExactScene x σ G) (ht : 8 ≤ t)
    (hc : 80+t ≤ c) :
    UniformForest.Marks (readAll G y Q R) (view σ) c (m*3+1) := by
  refine collect none (fun i => inspect y ⟨l.base,by omega⟩ ⟨r.base,by omega⟩ ht (by omega)
    [x.edge i]) h.live ?_
  intro i
  rw [h.edge]

structure Tags (m : ℕ) where
  home : Fin m → Fin 2
  other : Fin m → Fin 2
  changes : Readout m

def Tags.key (z : Tags m) (j : Fin m) := (z.changes.get j).elim none Prod.snd

def Tags.spec (σ : I ↪ Fin m) (z : Tags m) : Secant.Marks m I :=
  (z.home,z.other,fun i => z.key (σ i))

@[macro_inline] def marking (y : Channel p) (l : Station Q c t) (r : Station R c t)
    (h : ExactScene x σ G) (u : Support m) (hu : u = G.area) (ht : 8 ≤ t)
    (hc : 80+t ≤ c) :
    UniformForest.Marks (mark G y Q R) (Tags.spec σ) c (m*9+12) := by
  unfold mark
  have e := pinning (q:=Q.base) y ⟨l.base,by omega⟩ u
  have f := pinning (q:=R.base) y ⟨r.base,by omega⟩ u
  rw [hu] at e f
  refine UniformForest.Marks.pad (b:=m*3+3+(m*3+3+(m*3+1+1+1)+1)+1) ?_ (by omega)
  refine e.chain (b':=m*3+3+(m*3+1+1+1)+1) ?_
  intro a
  refine f.chain (b':=m*3+1+1+1) ?_
  intro b
  refine (readings y l r h ht hc).chain (b':=1) ?_
  intro z
  exact UniformForest.Marks.atom ⟨a,b,z⟩ rfl le_rfl

end Rank2.OnlineSecant

