import Rank2.OnlinePack.Narrow
import Rank2.OnlinePack.Mix
import Rank2.Auto.Continuation

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePack
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Circuit.Palette Code OnlineAssets
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {q : Desk A m (Channel p) T s} {f : Code A (Point s)}
     {E : Engine d m (Channel p)} {Y : Tool m s (Channel p)} {Z : Code A (Point d)}

variable {U : Support m} {x : UniformForest.Road m}
  {g₁ g₂ : Code A (Point m)}

namespace Station

@[macro_inline] def mixAt {q : Desk A m (Channel p) T (count U)} (e : Station q c t)
    (h : x.Fits U) (y : EC Z c b) (f : Runner E c) (u : ℕ) (l k : Script m p T)
    (z₁ : EC g₁ c r) (z₂ : EC g₂ c v) (hc : 4096+2*t+r+v ≤ c) :
    EC (Desk.blend E Z U u q l k g₁ g₂) (c+1) (18000+3*t+b) :=
  (atCount (W:=fun i => ∀ q : Guard (Desk A m (Channel p) T i), Station q.spec c t →
      ∀ σ : Fin i ↪ Fin m, EC (blend E Z σ u q.spec l k g₁ g₂) (c+1) (18000+3*t+b))
    h (fun i _ e σ => e.mixing y f σ u l k z₁ z₂ hc)
      (Guard.wrap q) (by rw [Guard.spec_wrap];exact e) (Path.inject h)).adjust
        (by rw [Guard.spec_wrap,Path.inject_eq];rfl)

variable {q' : Desk A m (Channel p) T (count U)}

theorem fold_cost {l k : Script m p T} :
    AtLeast (Desk.fold E Z U u q' l k g₁ g₂) (m+u) :=
  AtLeast.weaken (AtLeast.keep (AtLeast.none _) blend_cost) (by omega)

@[macro_inline] def fold (e : Station q' c t) (h : x.Fits U) (y : EC Z c b) (f : Runner E c)
    (u : ℕ) (l k : Script m p T) (z₁ : EC g₁ N r) (z₂ : EC g₂ N v)
    (hc : 5000+2*t ≤ c) (hN : 19000+c+r+v+3*t+b ≤ N) (hm : 1 ≤ m+u) :
    EC (Desk.fold E Z U u q' l k g₁ g₂) N 0 := by
  have e₃ := (e.before (Both (Point m) (Point m))).mixAt h (EC.fst.seq y) f u l k
    (EC.snd.seq EC.fst) (EC.snd.seq EC.snd) (by omega)
  exact (z₁.pair z₂).keepWork e₃ (AtLeast.weaken blend_cost hm) (by omega) (by omega)

@[macro_inline] def foldAny (e : Station q' c t) (h : x.Fits U) (y : EC Z c b)
    (f : Runner E c) (u : ℕ) (l k : Script m p T) (z₁ : EC g₁ N r) (z₂ : EC g₂ N v)
    (hc : 5000+2*t ≤ c) (hN : c+1 ≤ N) :
    EC (Desk.fold E Z U u q' l k g₁ g₂) N (19000+r+v+3*t+b) := by
  have e₃ := (e.before (Both (Point m) (Point m))).mixAt h (EC.fst.seq y) f u l k
    (EC.snd.seq EC.fst) (EC.snd.seq EC.snd) (by omega)
  exact ((z₁.pair z₂).keep (e₃.mono hN le_rfl)).up (by omega)
end Station

end Rank2.OnlinePack

