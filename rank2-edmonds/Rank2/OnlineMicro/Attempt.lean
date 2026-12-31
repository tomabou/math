import Rank2.OnlineMicro.Cell

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineMicro
open Online
open Forest Forest.Circuit Forest.Micro Internal Internal.Frag
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t r : ℕ} {Z : Code A (Point d)} {X : Code A (Point m)}
  {q : Circuit.Reader A (Key m J T)}

@[macro_inline] def attempt (hd : 15 ≤ d) (z : EC Z c t) (r : UniformForest.Reader q c t)
    (u : Request m J T) (hc : 65536+4*t ≤ c) :
    EC (Micro.attempt hd Z q u) c 1024 := by
  apply EC.up
  apply EC.keep (a:=64) (b:=8)
  · exact sampleEC r _ (fun l => trialEC hd z u.i u.j u.choice l (by omega)) (by omega)
  · emit_ec [(reads r (axes u.i u.j) (by omega)).sum u.rule]
  · omega

@[noinline,nospecialize] def probeEval (Z₀ : Guard (Code A (Point d)))
    (q₀ : Guard (Circuit.Reader A (Key m J T))) (hd : 15 ≤ d) (z : EC Z₀.spec c t)
    (r : UniformForest.Reader q₀.spec c t) (u : Request m J T) (hc : 65536+4*t ≤ c)
    {L : Type} [Field L] [DecidableEq L] (hh : L → ℕ) (xx : Online.Storage A L) :=
  (attempt hd z r u hc).run hh xx

@[noinline,nospecialize] def probe (Z₀ : Guard (Code A (Point d)))
    (q₀ : Guard (Circuit.Reader A (Key m J T))) (hd : 15 ≤ d) (z : EC Z₀.spec c t)
    (r : UniformForest.Reader q₀.spec c t) (u : Request m J T) (hc : 65536+4*t ≤ c) :
    EC (Micro.attempt hd Z₀.spec q₀.spec u) c 1024 where
  run hh xx := probeEval Z₀ q₀ hd z r u hc hh xx
  ok := fun hh _ _ hrep => (attempt hd z r u hc).ok hh hrep
  same := fun hh ll xx => (attempt hd z r u hc).same hh ll xx

@[macro_inline] def attemptEC (hd : 15 ≤ d) (z : EC Z c t) (r : UniformForest.Reader q c t)
    (u : Request m J T) (hc : 65536+4*t ≤ c) :
    EC (Micro.attempt hd Z q u) c 1024 :=
  Guard.call (P:=fun Z => EC Z c t → EC (Micro.attempt hd Z q u) c 1024)
    (fun Z₀ z => Guard.call (P:=fun q => UniformForest.Reader q c t → EC (Micro.attempt hd Z₀.spec q u) c 1024)
    (fun q₀ r => probe Z₀ q₀ hd z r u hc) q r) Z z

end Rank2.OnlineMicro

