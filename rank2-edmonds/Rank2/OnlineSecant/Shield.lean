import Rank2.OnlineSecant.Emit
import Rank2.OnlineSecant.Tags
import Rank2.UniformForest.Side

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

def cabling (e : Link m) (y : J) (w : Fin m → Fin 2) : List (Test (Key m J T)) :=
  (Side.pair e.i e.j).flatMap fun i =>
    .single (Circuit.entry (i,w i) y) :: if i = e.j then [] else
      [.single (Circuit.edge y e.j i),.single (Circuit.edge y i e.j)]

theorem cabling_eq (e : Link m) (y : J) (w : Fin m → Fin 2) :
    cabling (T:=T) e y w = tie e.tree y w := by
  rw [cabling,Side.pair_eq];rfl

def cat (l r : OnlinePile.Parcel (List T)) :=
  let q := prepend r.val l.val
  OnlinePile.Parcel.mk q.val (l.work+r.work+q.work+16)

theorem cat_ok {l r : OnlinePile.Parcel (List T)} {u v : List T}
    (hl : l.val = u) (hr : r.val = v) :
    (cat l r).val = u ++ v ∧ (cat l r).work = l.work+r.work+8*u.length+24 := by
  simp only [cat,(prepend_ok ..).1,(prepend_ok ..).2,hl,hr,true_and];omega

def walls (x : Frame m) (y : J) (T : Type) (a : Fin m → Fin 2) :
    Run (List (Test (Key m J T))) :=
  let q := roster x.span
  let e := write (fun i => [Test.single (Circuit.entry (i,a i) y)]) 64 q.val
  let r := write (fun i => cabling (T:=T) (x.src.edge i) y a) 524288 x.ids
  let z := cat e r
  .step z.val (q.work+z.work+16)

variable [Fintype I] [Address I] {x : Frame m}

theorem Valid.sparse (h : Valid x σ G) : G.mass ≤ 3*m := by
  have := h.exact.aligned.width
  have := room G.axes
  unfold Node.mass;omega

theorem walls_ok (h : Valid x σ G) (y : J) (T : Type) (a : Fin m → Fin 2) :
    Post (walls x y T a) (600000*m+160) 0 (· = shelter G y a) := by
  let z := fun i => [Test.single (Circuit.entry (T:=T) (i,a i) y)]
  let g := fun i => cabling (T:=T) (x.src.edge i) y a
  let r := roster x.span
  have he : r.val = ordered (Finset.univ.filter fun i => G.area i) :=
    (roster_ok _).val.trans (by rw [h.area,ordered_axes])
  have hu : r.val.flatMap z = air G.area y a := by rw [he];rfl
  have hv : x.ids.flatMap g = (ordered Finset.univ).flatMap
      (fun i => tie (T:=T) (G.edge i).tree y a) := by
    rw [h.ids,List.flatMap_map]
    congr 1
    funext i
    exact (cabling_eq ..).trans (by rw [h.exact.edge])
  have hs : r.val.flatMap z ++ x.ids.flatMap g = shelter G y a := by
    rw [hu,hv];rfl
  have hc := cat_ok (write_ok z 64 r.val).1 (write_ok g 524288 x.ids).1
  refine ⟨hc.1.trans hs,?_,le_rfl⟩
  have ha : (r.val.flatMap z).length + (x.ids.flatMap g).length ≤ 242*G.mass := by
    rw [←List.length_append,hs]
    exact (OnlinePile.weigh_ok _).2.2.trans (shelter_size ..)
  have hl : r.val.length ≤ m := by rw [he,length_ordered];exact room _
  have := h.labels
  have := h.sparse
  have hr : r.work ≤ m*192+16 := (roster_ok _).work
  change r.work+(cat (write z 64 r.val) (write g 524288 x.ids)).work+16 ≤ _
  rw [hc.2,(write_ok ..).2,(write_ok ..).2]
  omega

def guarantee (x : Frame m) (y : J) (z : Tags m) :
    Run (List (Test (Key m J (Value m)))) :=
  let a := walls x y (Value m) z.other
  let b := write (fun i => [Test.single (Secant.compare y (x.src.edge i) (z.key i))])
    524288 x.ids
  let r := prepend b.val a.val
  .step r.val (a.work+b.work+r.work+48)

theorem guaranteed (h : Valid x σ G) (y : J) (z : Tags m) :
    Post (guarantee x y z) (1200000*m+256) 0
      (· = secure G y z.other (Tags.spec σ z).2.2) := by
  let g := fun i => [Test.single (Secant.compare y (x.src.edge i) (z.key i))]
  let a := walls x y (Value m) z.other
  let b := write g 524288 x.ids
  have ha := walls_ok h y (Value m) z.other
  have hh : b.val = (ordered Finset.univ).flatMap
      (fun i => [Test.single (Secant.compare y (G.edge i) ((Tags.spec σ z).2.2 i))]) := by
    rw [show b.val = _ from (write_ok ..).1,h.ids,List.flatMap_map]
    congr 1
    funext i
    dsimp only [g,Tags.spec];rw [h.exact.edge]
  have hw : a.val.length ≤ 242 * G.mass := by
    rw [show a.val = _ from ha.val]
    exact (OnlinePile.weigh_ok _).2.2.trans (shelter_size ..)
  refine ⟨?_,?_,le_rfl⟩
  · exact (prepend_ok b.val a.val).1.trans (by rw [hh,show a.val = _ from ha.val];rfl)
  · have ht : a.work ≤ _ := ha.work
    have hv : (x.ids.flatMap g).length = x.ids.length := by simp [List.length_flatMap,g]
    have := h.sparse
    have := h.labels
    change a.work+b.work+(prepend b.val a.val).work+48 ≤ _
    rw [(prepend_ok ..).2,show b.work = _ from (write_ok g 524288 x.ids).2,hv]
    omega

end Rank2.OnlineSecant

