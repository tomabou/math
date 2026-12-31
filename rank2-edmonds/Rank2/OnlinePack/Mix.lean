import Rank2.OnlinePack.Blend

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePack
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Circuit.Palette Code OnlineAssets
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {q : Desk A m (Channel p) T s} {f : Code A (Point s)}
     {E : Engine d m (Channel p)} {Y : Tool m s (Channel p)} {Z : Code A (Point d)}
variable {g₁ g₂ : Code A (Point m)}

@[noinline,nospecialize] def mixTaskEval (q₀ : Guard (Desk A m (Channel p) T s)) (Z₀ : Guard (Code A (Point d)))
    (E₀ : Guard (Engine d m (Channel p))) (g₁₀ : Guard (Code A (Point m)))
    (g₂₀ : Guard (Code A (Point m))) (e : Station q₀.spec c t) (y : EC Z₀.spec c b)
    (f : Runner E₀.spec c) (σ : Fin s ↪ Fin m) (u : ℕ) (l : Script m p T) (k : Script m p T)
    (x : EC g₁₀.spec c r) (z : EC g₂₀.spec c v) (hc : 4096+2*t+r+v ≤ c)
    {L : Type} [Field L] [DecidableEq L] (hh : L → ℕ) (xx : Online.Storage A L) :=
  (e.mix y f σ u l k x z hc).run hh xx

@[noinline,nospecialize] def mixTask (q₀ : Guard (Desk A m (Channel p) T s)) (Z₀ : Guard (Code A (Point d)))
    (E₀ : Guard (Engine d m (Channel p))) (g₁₀ : Guard (Code A (Point m)))
    (g₂₀ : Guard (Code A (Point m))) (e : Station q₀.spec c t) (y : EC Z₀.spec c b)
    (f : Runner E₀.spec c) (σ : Fin s ↪ Fin m) (u : ℕ) (l : Script m p T) (k : Script m p T)
    (x : EC g₁₀.spec c r) (z : EC g₂₀.spec c v) (hc : 4096+2*t+r+v ≤ c) :
    EC (blend E₀.spec Z₀.spec σ u q₀.spec l k g₁₀.spec g₂₀.spec) (c+1) (18000+3*t+b) where
  run hh xx := mixTaskEval q₀ Z₀ E₀ g₁₀ g₂₀ e y f σ u l k x z hc hh xx
  ok := fun hh _ _ hx => (e.mix y f σ u l k x z hc).ok hh hx
  same := fun hh ll xx => (e.mix y f σ u l k x z hc).same hh ll xx

@[macro_inline] def Station.mixing (e : Station q c t) (y : EC Z c b) (f : Runner E c) (σ : Fin s ↪ Fin m)
    (u : ℕ) (l : Script m p T) (k : Script m p T) (x : EC g₁ c r) (z : EC g₂ c v)
    (hc : 4096+2*t+r+v ≤ c) :
    EC (blend E Z σ u q l k g₁ g₂) (c+1) (18000+3*t+b) :=
  Guard.call (P:=fun q => Station q c t → EC (blend E Z σ u q l k g₁ g₂) (c+1) (18000+3*t+b))
    (fun q₀ e => Guard.call (P:=fun Z => EC Z c b → EC (blend E Z σ u q₀.spec l k g₁ g₂) (c+1) (18000+3*t+b))
    (fun Z₀ y => Guard.call (P:=fun E => Runner E c → EC (blend E Z₀.spec σ u q₀.spec l k g₁ g₂) (c+1) (18000+3*t+b))
    (fun E₀ f => Guard.call (P:=fun g₁ => EC g₁ c r → EC (blend E₀.spec Z₀.spec σ u q₀.spec l k g₁ g₂) (c+1) (18000+3*t+b))
    (fun g₁₀ x => Guard.call (P:=fun g₂ => EC g₂ c v → EC (blend E₀.spec Z₀.spec σ u q₀.spec l k g₁₀.spec g₂) (c+1) (18000+3*t+b))
    (fun g₂₀ z => mixTask q₀ Z₀ E₀ g₁₀ g₂₀ e y f σ u l k x z hc) g₂ z) g₁ x) E f) Z y) q e

end Rank2.OnlinePack

