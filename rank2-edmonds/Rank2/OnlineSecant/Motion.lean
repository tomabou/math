import Rank2.OnlineSecant.Shield
import Rank2.OnlinePack.Align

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

variable {Q R : Desk A m (Channel p) Unit s}

noncomputable def motion (E : Engine d m (Channel p)) (Z : Code A (Point d)) (y : Channel p)
    (S : Fin s ↪ Fin m) (Q R : Desk A m (Channel p) Unit s)
    (u : ℕ) (l : Script m p Unit) (r : Script m p (Value m)) : Code A (Couple m) :=
  .keep (Desk.align E Z u S Q l (tint y Q R) r)
    (.pair ((Q.pull .fst).masked S .snd) ((R.pull .fst).masked S .snd))

@[macro_inline] def motionEC (f : Runner E c) (z : EC Z c t)
    (y : Channel p) (S : Fin s ↪ Fin m) (a : Station Q c t) (b : Station R c t)
    (u : ℕ) (l : Script m p Unit) (r : Script m p (Value m))
    (ht : 8 ≤ t) (hc : 256+2*t ≤ c) :
    EC (motion E Z y S Q R u l r) (c+1) (300+3*t) := by
  have e : Station (tint y Q R) c t := ⟨b.center,
    (frozen y (q:=Q.base) (q':=R.base) ⟨a.base,by omega⟩ ⟨b.base,by omega⟩ ht).slot,b.west,b.east⟩
  have bl := (a.before (Point s)).masked S EC.snd (by omega)
  have br := (b.before (Point s)).masked S EC.snd (by omega)
  exact ((a.align e z f u S l r (by omega)).keep
    ((bl.pair br).mono (Nat.le_succ _) le_rfl)).up (by omega)

@[noinline,nospecialize] def motionCoreEval (E₀ : Guard (Engine d m (Channel p))) (Z₀ : Guard (Code A (Point d)))
    (Q₀ : Guard (Desk A m (Channel p) Unit s)) (R₀ : Guard (Desk A m (Channel p) Unit s))
    (f : Runner E₀.spec c) (z : EC Z₀.spec c t) (y : Channel p) (S : Fin s ↪ Fin m)
    (a : Station Q₀.spec c t) (b : Station R₀.spec c t) (u : ℕ) (l : Script m p Unit)
    (r : Script m p (Value m)) (ht : 8 ≤ t) (hc : 256+2*t ≤ c)
    {L : Type} [Field L] [DecidableEq L] (hh : L → ℕ) (xx : Online.Storage A L) :=
  (motionEC f z y S a b u l r ht hc).run hh xx

@[noinline,nospecialize] def motionCore (E₀ : Guard (Engine d m (Channel p))) (Z₀ : Guard (Code A (Point d)))
    (Q₀ : Guard (Desk A m (Channel p) Unit s)) (R₀ : Guard (Desk A m (Channel p) Unit s))
    (f : Runner E₀.spec c) (z : EC Z₀.spec c t) (y : Channel p) (S : Fin s ↪ Fin m)
    (a : Station Q₀.spec c t) (b : Station R₀.spec c t) (u : ℕ) (l : Script m p Unit)
    (r : Script m p (Value m)) (ht : 8 ≤ t) (hc : 256+2*t ≤ c) :
    EC (motion E₀.spec Z₀.spec y S Q₀.spec R₀.spec u l r) (c+1) (300+3*t) where
  run hh xx := motionCoreEval E₀ Z₀ Q₀ R₀ f z y S a b u l r ht hc hh xx
  ok := fun hh _ _ hrep => (motionEC f z y S a b u l r ht hc).ok hh hrep
  same := fun hh ll xx => (motionEC f z y S a b u l r ht hc).same hh ll xx

@[macro_inline] def motionRun (f : Runner E c) (z : EC Z c t) (y : Channel p) (S : Fin s ↪ Fin m)
    (a : Station Q c t) (b : Station R c t) (u : ℕ) (l : Script m p Unit) (r : Script m p (Value m))
    (ht : 8 ≤ t) (hc : 256+2*t ≤ c) :
    EC (motion E Z y S Q R u l r) (c+1) (300+3*t) :=
  Guard.call (P:=fun E => (Runner E c) → EC (motion E Z y S Q R u l r) (c+1) (300+3*t))
    (fun E₀ f => Guard.call (P:=fun Z => (EC Z c t) → EC (motion E₀.spec Z y S Q R u l r) (c+1) (300+3*t))
    (fun Z₀ z => Guard.call (P:=fun Q => (Station Q c t) → EC (motion E₀.spec Z₀.spec y S Q R u l r) (c+1) (300+3*t))
    (fun Q₀ a => Guard.call (P:=fun R => (Station R c t) → EC (motion E₀.spec Z₀.spec y S Q₀.spec R u l r) (c+1) (300+3*t))
    (fun R₀ b => motionCore E₀ Z₀ Q₀ R₀ f z y S a b u l r ht hc) R b) Q a) Z z) E f

end Rank2.OnlineSecant

