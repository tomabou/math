import Rank2.OnlineSecant.Scene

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

structure Frame (m : ℕ) where
  src : Scene m
  ids : List (Fin m)
  lines : List (Fin m)
  span : Support m
  road : UniformForest.Road m
  size : ℕ

variable [Address I] [Fintype I] {x : Scene m} {z : Frame m}

structure Valid (z : Frame m) (σ : I ↪ Fin m) (G : Node m I) : Prop where
  exact : ExactScene z.src σ G
  ids : z.ids = (ordered Finset.univ).map σ
  lines : z.lines = axesList G.axes
  area : z.span = G.area
  road : z.road.Fits G.area
  size : z.size = G.mass

def frame (x : Scene m) : Run (Frame m) :=
  let a := roster x.live
  let b := roster x.axis
  let u := x.domain
  let r := describe u.val
  let s := x.size
  .step ⟨x,a.val,b.val,u.val,r.val,s.val⟩ (a.work+b.work+u.work+r.work+s.work+48)

theorem frame_ok (h : ExactScene x σ G) :
    Post (frame x) (1200*m+512) 0 (fun z => Valid z σ G) := by
  have hd := h.domain
  have ht := described x.domain.val
  unfold frame
  refine ⟨⟨h,h.list,?_,hd.val,?_,h.size.val⟩,?_,le_rfl⟩
  · rw [←h.axes];exact (roster_ok _).val
  · rw [←hd.val];exact ht.val
  · have := (roster_ok x.live).work
    have := (roster_ok x.axis).work
    have := ht.work
    have := hd.work
    have := h.size.work
    dsimp only [Run.step];omega

namespace Valid

theorem width (h : Valid z σ G) : z.ids.length = Fintype.card I := by rw [h.ids];simp

theorem empty (h : Valid z σ G) : z.ids.isEmpty = true ↔ IsEmpty I := by
  rw [←Fintype.card_eq_zero_iff,←h.width]
  simp

theorem labels (h : Valid z σ G) : z.ids.length ≤ m :=
  h.width.le.trans h.exact.aligned.width

theorem length (h : Valid z σ G) : z.lines.length = count G.axes := by rw [h.lines,axes_length]

theorem axes (h : Valid z σ G) : z.lines.length ≤ m := h.length.le.trans (room _)

end Valid

end Rank2.OnlineSecant

