import Rank2.OnlineSecant.Trials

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

variable [Address I] [Fintype I] {x : Frame m} {D : Halves m}
  {Q R : Desk A m (Channel p) Unit (count G.area)}

open Micro Circuit.Job
variable {X : Code A (Point m)}

def relax (j : Travel.Item A m p c b) (h : b ≤ t) : Travel.Item A m p c t :=
  ⟨j.source,⟨j.payload.mask,j.payload.correct,j.payload.sites,j.payload.once,
    j.payload.listed,j.payload.rules,j.payload.valid,j.payload.point.up h⟩⟩

@[macro_inline] def requestAt (hd : 15 ≤ d) (z : EC Z c t) (w : EC X c t)
    (y : Channel p) (u : Jobs.Batch σ (Face m)) (ht : 32 ≤ t)
    (hc : 65536+4*t ≤ c) (i : Fin m) : Travel.Item A m p c t :=
  relax (OnlineMicro.job hd z w (Side.request y y (face u i)) hc) ht

omit [Fintype I] [Address I] in
theorem requestAt_eq (hd : 15 ≤ d) (z : EC Z c t) (w : EC X c t)
    (y : Channel p) (u : Jobs.Batch σ (Face m)) (ht : 32 ≤ t)
    (hc : 65536+4*t ≤ c) (i : I) :
    Travel.Item.view (requestAt hd z w y u ht hc (σ i)) = item hd Z X y Unit (u.val i) := by
  exact (OnlineMicro.job_view hd z w _ hc).trans (by rw [face_eq];rfl)

@[macro_inline] def submit (hd : 15 ≤ d) (z : EC Z c t) (w : EC X c t)
    (y : Channel p) (x : Frame m) (u : Jobs.Batch σ (Face m)) (ht : 32 ≤ t)
    (hc : 65536+4*t ≤ c) :=
  let v := each (fun i => requestAt hd z w y u ht hc i) 524288 x.ids
  let r := OnlinePile.group v.val
  OnlinePile.Parcel.mk r.val (v.work+r.work+48)

theorem submitted (hd : 15 ≤ d) (z : EC Z c t) (w : EC X c t)
    (y : Channel p) (h : Valid x σ G) (u : Jobs.Batch σ (Face m)) (ht : 32 ≤ t)
    (hc : 65536+4*t ≤ c) :
    OnlinePile.Group.Ok (batch hd Z X y Unit u.val) (submit hd z w y x u ht hc).val ∧
    (submit hd z w y x u ht hc).work ≤ 900000*m+600 := by
  let b := requestAt hd z w y u ht hc
  let v := each b 524288 x.ids
  have he : Travel.Jobs.view v.val = batch hd Z X y Unit u.val := by
    unfold Travel.Jobs.view batch
    rw [show v.val = _ from (each_ok b 524288 x.ids).1,h.ids,List.map_map,List.map_map]
    congr 1
    funext i
    exact requestAt_eq hd z w y u ht hc i
  obtain ⟨hr,hv⟩ := OnlinePile.grouped v.val
  rw [he] at hr hv
  refine ⟨hr,?_⟩
  have hl : volume (batch hd Z X y Unit u.val) ≤ 656*Fintype.card I := batch_volume
  have := h.labels
  have := h.exact.aligned.width
  change v.work+(OnlinePile.group v.val).work+48 ≤ _
  rw [show v.work = _ from (each_ok b 524288 x.ids).2]
  omega

def withinMask (v u : Support m) :=
  Activation.every fun i => Run.step (!v i || u i) 32

theorem within_ok (v u : Support m) :
    Post (withinMask v u) (43*m+8) 0 (fun k => k = true ↔ Inside v u) := by
  have he := Activation.every_ok (w:=32) (P:=fun i => v i = true → u i = true)
    (f:=fun i => Run.step (!v i || u i) 32)
    (fun i => ⟨by cases v i <;> simp [Run.step],le_rfl,le_rfl⟩)
  exact he.mono (by unfold sweepW;omega) le_rfl

end Rank2.OnlineSecant

