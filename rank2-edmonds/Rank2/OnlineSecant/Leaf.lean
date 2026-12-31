import Rank2.OnlineSecant.Submit

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineSecant
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Secant OnlineAssets OnlinePack
open UniformDense (fill Post fill_ok)
open UniformForest
open scoped Classical
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}
   {G : Node m I} {σ : I ↪ Fin m}

variable [Address I] [Fintype I] {x : Frame m} {D : Halves m}
  {Q R : Desk A m (Channel p) Unit (count G.area)}

open Micro Circuit.Job

@[macro_inline] def solution (u : Jobs.Batch σ (Face m)) : Answers m := fun i => signal (face u i)

omit [Address I] [Fintype I] in
theorem solution_eq (u : Jobs.Batch σ (Face m)) :
    signals σ (solution u) = signal ∘ u.val := by
  funext i
  exact congrArg signal (face_eq u i)

variable {L : List (Travel.Work A m p)}

@[macro_inline] def deliver (f : Runner E c) (z : EC Z c t)
    (a : Station Q c t) (h : Valid x σ G) (s : ℕ)
    (u : Jobs.Batch σ (Face m)) (v : OnlinePile.Group A m p c t) (hv : v.Ok L)
    (hc : 65536+4*t ≤ c) :
    FF' (if he : Inside (footprint L) G.area then
          Flow.send (V:=fun _ : I → Signal m => Point m) (signal ∘ u.val)
            (pile E Z s L (Q.narrow he))
        else Flow.fail)
      (signals σ) (OnlinePile.charge c t s) (43*m+t+12) := by
  let k := withinMask v.data.active x.span
  have hk := within_ok v.data.active x.span
  have hb : k.val = true ↔ Inside (footprint L) G.area :=
    hk.val.trans (by rw [hv.stat.active,h.area])
  refine FF'.pad (FF'.charge k ⟨hk.work,Nat.eq_zero_of_le_zero hk.peak⟩ (a:=t+2)
    (FF'.byTag _ hb ?_ ?_)) (by omega)
  · intro he
    rw [←solution_eq]
    exact FF'.send _ (OnlinePile.invoke (OnlinePile.passed f z (by omega) s)
      v hv (a.narrow hv.covered h.road he))
  · intro _
    exact FF'.fail.pad (by omega)

@[macro_inline] def leafFF (hd : 15 ≤ d) (f : Runner E c) (z : EC Z c t)
    (y : Channel p) (a : Station Q c t) (h : Valid x σ G) (j : Fin m) (s : ℕ)
    (ht : 32 ≤ t) (hc : 65536+4*t ≤ c) :
    FF' (Secant.leaf E Z G y Q j hd s) (signals σ) (OnlinePile.charge c t s)
      (4000000*m+t+720) := by
  dsimp only [Secant.leaf]
  have hm : c ≤ OnlinePile.charge c t s := by unfold OnlinePile.charge;omega
  refine FF'.pad (((allTrials hd z y a h j hc).mono hm le_rfl).bind
    (b':=900043*m+t+620) ?_) (by omega)
  intro u
  let r := submit hd z a.center y x u ht hc
  have hs := submitted hd z a.center y h u ht hc
  refine FF'.pad (FF'.charge (Run.step () r.work) (b:=900000*m+600) ⟨hs.2,rfl⟩
    (deliver f z a h s u r.val hs.1 hc)) (by omega)

end Rank2.OnlineSecant

