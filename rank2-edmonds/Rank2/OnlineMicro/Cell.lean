import Rank2.OnlineMicro.Trial

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineMicro
open Online
open Forest Forest.Circuit Forest.Micro Internal Internal.Frag
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t r : ℕ} {Z : Code A (Point d)} {X : Code A (Point m)}
  {q : Circuit.Reader A (Key m J T)}

@[macro_inline] def cellEC (r : UniformForest.Reader q c t) (σ : Fin 2 → Fin m)
    (hc : t+64 ≤ c) (k : Key m J T) : EC (Micro.read q σ k) c (t+2) :=
  (readEC r σ hc).slot k

@[noinline,nospecialize] def atCellEval (q₀ : Guard (Circuit.Reader A (Key m J T)))
    (r : UniformForest.Reader q₀.spec c t) (σ : Fin 2 → Fin m) (hc : t+64 ≤ c) (k : Key m J T)
    {L : Type} [Field L] [DecidableEq L] (hh : L → ℕ) (xx : Online.Storage (Context A) L) :=
  (cellEC r σ hc k).run hh xx

@[noinline,nospecialize] def atCell (q₀ : Guard (Circuit.Reader A (Key m J T)))
    (r : UniformForest.Reader q₀.spec c t) (σ : Fin 2 → Fin m) (hc : t+64 ≤ c) (k : Key m J T) :
    EC (Micro.read q₀.spec σ k) c (t+2) where
  run hh xx := atCellEval q₀ r σ hc k hh xx
  ok := fun hh _ _ hrep => (cellEC r σ hc k).ok hh hrep
  same := fun hh ll xx => (cellEC r σ hc k).same hh ll xx

@[macro_inline] def probeCell (r : UniformForest.Reader q c t) (σ : Fin 2 → Fin m) (hc : t+64 ≤ c)
    (k : Key m J T) :
    EC (Micro.read q σ k) c (t+2) :=
  Guard.call (P:=fun q => UniformForest.Reader q c t → EC (Micro.read q σ k) c (t+2))
    (fun q₀ r => atCell q₀ r σ hc k) q r

@[macro_inline] def reads (r : UniformForest.Reader q c t)
    (σ : Fin 2 → Fin m) (hc : t+64 ≤ c) :
    UniformForest.Reader (Micro.read q σ) c (t+2) :=
  ⟨probeCell r σ hc,by omega⟩

end Rank2.OnlineMicro

