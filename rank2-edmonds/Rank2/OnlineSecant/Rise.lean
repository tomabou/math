import Rank2.OnlineSecant.Results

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

variable {F : I → Bool} {l r' : Frame m}
  {L : Reply A m {i // F i = true}} {R' : Reply A m {i // ¬F i = true}}

@[macro_inline] def riseFF (f : Runner E c) (z : EC Z c t)
    (y : Channel p) (a : Station Q c t) (h : Valid x σ G)
    (k : Support m) (hk : ∀ i, k (σ i) = F i)
    (hl : Valid l (leftMap σ F) (G.left F))
    (hr : Valid r' (rightMap σ F) (G.right F))
    (el : FF' L (signals (leftMap σ F)) N b)
    (er : FF' R' (signals (rightMap σ F)) N b)
    (hc : 5000+2*t ≤ c) (hn : c+1 ≤ N) :
    FF' (Secant.rise E Z G y Q F L R') (signals σ) N
      (1100000*m+20000+4*t+2*b) := by
  unfold Secant.rise
  refine FF'.pad ((el.retain).bind (b':=1100000*m+19500+4*t+b) ?_) (by omega)
  intro left
  refine FF'.pad (((FF'.after EC.fst er).retain).bind
    (b':=1100000*m+19000+4*t) ?_) (by omega)
  intro right
  let o := rejoin k left right
  let u := rules l y Unit left
  let v := rules r' y Unit right
  have ho := rejoined k hk left right
  have hu := rules_ok hl y Unit left
  have hv := rules_ok hr y Unit right
  have e := ((a.before (Point m)).before (Point m)).mixAt h.road
    (EC.fst.seq (EC.fst.seq z)) f (1024*x.size) u.val v.val
      (EC.fst.seq EC.snd) EC.snd (by omega)
  rw [←ho.val]
  refine FF'.pad (FF'.charge o ⟨ho.work,rfl⟩ (FF'.charge u ⟨hu.work,rfl⟩
    (FF'.charge v ⟨hv.work,rfl⟩ (FF'.send _ ((e.mono hn le_rfl).adjust ?_))))) (by omega)
  rw [h.size,show u.val = _ from hu.val,show v.val = _ from hv.val]

end Rank2.OnlineSecant

