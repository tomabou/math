import Rank2.OnlineSecant.Motion
import Rank2.OnlineSecant.Branch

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

variable {U : Support m} {L R' : Desk A m (Channel p) Unit (count U)}
   {r₀ : UniformForest.Road m}

@[macro_inline] def motionAt (f : Runner E c) (z : EC Z c t)
    (y : Channel p) (h : r₀.Fits U) (a : Station L c t) (b : Station R' c t)
    (u : ℕ) (l : Script m p Unit) (r : Script m p (Value m))
    (ht : 8 ≤ t) (hc : 256+2*t ≤ c) :
    EC (motion E Z y (Component.points U) L R' u l r) (c+1) (300+3*t) :=
  (atCount (W:=fun i => ∀ q r' : Guard (Desk A m (Channel p) Unit i), Station q.spec c t →
      Station r'.spec c t → ∀ σ : Fin i ↪ Fin m,
      EC (motion E Z y σ q.spec r'.spec u l r) (c+1) (300+3*t))
    h (fun i _ _ a b σ => motionRun f z y σ a b u l r ht hc)
      (Guard.wrap L) (Guard.wrap R') (by rw [Guard.spec_wrap];exact a)
      (by rw [Guard.spec_wrap];exact b) (Path.inject h)).adjust
        (by rw [Guard.spec_wrap,Guard.spec_wrap,Path.inject_eq])

@[macro_inline] def divideEC (f : Runner E c) (z : EC Z c t)
    (y : Channel p) (a : Station Q c t) (b : Station R c t)
    (h : Valid x σ G) (hd : Sections D G) (e : Tags m)
    (ht : 8 ≤ t) (hc : 256+2*t ≤ c) :
    EC (Secant.divide E Z G y Q R (Tags.spec σ e)) (c+1)
      (1800000*m+800+3*t) := by
  have hu := walls_ok h y Unit e.home
  have hv := guaranteed h y e
  let l := walls x y Unit e.home
  let r := guarantee x y e
  have j := motionAt f z y hd.road
    (a.narrow hd.road h.road G.lower_in) (b.narrow hd.road h.road G.lower_in)
    (1024*x.size) l.val r.val ht hc
  refine EC.up (EC.charge l ⟨hu.work,rfl⟩ (EC.charge r ⟨hv.work,rfl⟩
    (j.adjust ?_))) (by omega)
  rw [h.size,show l.val = _ from hu.val,show r.val = _ from hv.val]
  rfl

end Rank2.OnlineSecant

