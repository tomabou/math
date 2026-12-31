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

variable [Fintype I] [Fintype J] {v : Curtain Y e}

theorem hit (q : J ≃ I) (v : Curtain Y e) (i j : Line m) :
    Hit v.panels (i,j) ↔ Hit (Rename.cover q v).panels (i,j) := by
  unfold Hit
  exact exists_congr fun z => by rw [Rename.region]

@[macro_inline] def row (q : J ≃ I) {i : Line m} (u : Row v.panels i) :
    Row (Rename.cover q v).panels i := by
  have hp : (fun j => Hit v.panels (i,j)) = (fun j => Hit (Rename.cover q v).panels (i,j)) :=
    funext fun j => propext (hit q v i j)
  let K := fun P : Line m → Prop =>
    {z : OnlineFrame.Range (Subtype P) // z.items.length ≤ 2*Fintype.card I}
  let z := Eq.mp (congrArg K hp) ⟨u.keys,u.size⟩
  refine ⟨u.flag,fun j => (u.test j).trans (hit q v i j),
    fun j h => u.owner j ((hit q v i j).mpr h),?_,z.val,?_⟩
  · intro j h
    rw [u.unique]
    exact Y.cover.unique (in_lines.mp (Finset.mem_product.mp
      ((hit q v i j).mpr h).choose_spec).1) (in_lines.mp (Finset.mem_product.mp h.choose_spec).1)
  exact z.property.trans_eq (congrArg (2*·) (Fintype.card_congr q.symm))

end Rank2.OnlineRename

