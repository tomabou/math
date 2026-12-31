import Rank2.OnlineSecant.Order
import Rank2.UniformForest.Compact
import Rank2.UniformForest.Assured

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

def roster (u : Support m) := (Queue.Compact.build (Option.guard fun i => u i)).run

theorem roster_ok (u : Support m) :
    Post (roster u) (m*192+16) 0 (fun l => l = axesList u) := by
  refine (Queue.Compact.valid _).imp (fun l hl => ?_)
  rw [hl,List.filterMap_eq_filter];rfl

theorem room (u : Support m) : count u ≤ m := by
  unfold count
  exact (Finset.card_filter_le ..).trans (by simp)

structure Scene (m : ℕ) where
  axis : Support m
  table : Vector (Option (Link m)) m

def Scene.live (x : Scene m) (i : Fin m) := (x.table.get i).isSome
def Scene.edge (x : Scene m) (i : Fin m) := (x.table.get i).getD ⟨i,i⟩

structure ExactScene [Address I] (x : Scene m) (σ : I ↪ Fin m) (G : Node m I) : Prop where
  aligned : Aligned σ
  axes : x.axis = G.axes
  live : Jobs.Occupies σ x.live
  read : ∀ i, x.table.get (σ i) = some (G.edge i)

variable {x : Scene m} [Address I]

theorem ExactScene.edge (h : ExactScene x σ G) (i : I) : x.edge (σ i) = G.edge i := by
  simp [Scene.edge,h.read]

variable [Fintype I]

theorem ExactScene.list (h : ExactScene x σ G) :
    (roster x.live).val = (ordered Finset.univ).map σ :=
  (roster_ok x.live).val.trans (h.aligned.listed _ h.live)

theorem ExactScene.width (h : ExactScene x σ G) :
    (roster x.live).val.length = Fintype.card I := by rw [h.list];simp

theorem ExactScene.empty (h : ExactScene x σ G) :
    (roster x.live).val.isEmpty = true ↔ IsEmpty I := by
  rw [← Fintype.card_eq_zero_iff,← h.width]
  simp

def Scene.size (x : Scene m) :=
  let a := roster x.axis
  let b := roster x.live
  let c := OnlinePile.extent a.val
  let d := OnlinePile.extent b.val
  Run.step (c.val+2*d.val) (a.work+b.work+c.work+d.work+32)

theorem extent_bound (u : Support m) :
    (OnlinePile.extent (roster u).val).work ≤ 8*m+8 := by
  rw [(OnlinePile.extent_ok _).2,(roster_ok _).val,axes_length];have := room u;omega

theorem ExactScene.size (h : ExactScene x σ G) :
    Post x.size (400*m+80) 0 (· = G.mass) := by
  unfold Scene.size
  refine ⟨?_,?_,le_rfl⟩
  · simp only [Run.step,(OnlinePile.extent_ok _).1,h.width,(roster_ok G.axes).val,axes_length,h.axes,
      Node.mass]
  · have := (roster_ok x.live).work
    have := (roster_ok x.axis).work
    have := extent_bound x.live
    have := extent_bound x.axis
    dsimp only [Run.step];omega

def visit (x : Scene m) (v : Vector Bool m) : List (Fin m) → Run (Vector Bool m)
  | [] => .step v 8
  | i::l =>
    let e := x.edge i
    let q := visit x ((v.set e.i.val true e.i.isLt).set e.j.val true e.j.isLt) l
    .step q.val (q.work+48)

theorem visit_ok (x : Scene m) (v : Vector Bool m) (l : List (Fin m)) :
    (∀ j, (visit x v l).val.get j = true ↔ v.get j = true ∨
      ∃ i ∈ l, (x.edge i).sites j = true) ∧ (visit x v l).work = 48*l.length+8 := by
  induction l generalizing v with
  | nil => simp [visit,Run.step]
  | cons i l ih =>
    let e := x.edge i
    have h := ih ((v.set e.i.val true e.i.isLt).set e.j.val true e.j.isLt)
    dsimp only [e] at h
    simp only [visit,Run.step,h.2,List.length_cons]
    refine ⟨fun j => ?_,by omega⟩
    rw [h.1,get_write,get_write]
    simp only [Link.sites,Internal.pairMask,decide_eq_true_eq,List.mem_cons]
    grind

def Scene.domain (x : Scene m) : Run (Support m) :=
  let a := roster x.live
  let b := clear m false
  let d := visit x b.val a.val
  .step (fun i => x.axis i || d.val.get i) (a.work+b.work+d.work+32)


theorem ExactScene.domain (h : ExactScene x σ G) :
    Post x.domain (256*m+64) 0 (· = G.area) := by
  have hv := visit_ok x (clear m false).val (roster x.live).val
  unfold Scene.domain
  refine ⟨?_,?_,le_rfl⟩
  · funext j
    apply Bool.eq_iff_iff.mpr
    simp only [Node.area,Run.step,Bool.or_eq_true,h.axes,hv.1,get_clear,Bool.false_eq_true,false_or,
      joint_apply,areas_iff]
    rw [h.list]
    simp [h.edge]
  · dsimp only [Run.step]
    rw [hv.2,h.width]
    have := (roster_ok x.live).work
    have := h.aligned.width
    change _ + (6*m+6) + _ + _ ≤ _
    omega

end Rank2.OnlineSecant

