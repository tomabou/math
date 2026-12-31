import Rank2.UniformForest.InteriorShort
import Rank2.OnlineMicro.Job

set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}


open Forest.Micro Queue OnlineMicro
variable {L : Bank A Unit (Line m)} {D : Code A (Point m)}

namespace Gain

@[macro_inline] def observed (v : Reader q c t) (r : ∀ i j, EC (L i j) c t)
    (e : Badge m p) (hc : 65536+4*t ≤ c) :
    EC (observe L (e.column q) (axes e.i e.j)) c 0 := by
  emit_ec [v.slot,r,@sumLine]

@[macro_inline] def check (hd : 15 ≤ d) (z : EC Z c t) (v : Reader q c t)
    (r : ∀ i j, EC (L i j) c t)
    (e : Badge m p) (k : Choice) (hc : 65536+4*t ≤ c) :
    EC (verify hd Z q L (e.column q) e.i e.j k) c 1024 := by
  apply EC.up
  apply EC.keep (a:=64) (b:=8)
  · exact sampleEC v _ (fun l => trialEC hd z e.i e.j k l (by omega)) (by omega)
  · emit_ec [observed v r e hc]
  · omega

@[macro_inline] def run (hd : 15 ≤ d) (z : EC Z c t) (v : Reader q c t)
    (r : ∀ i j, EC (L i j) c t) (x : EC D c t)
    (e : Badge m p) (hc : 65536+4*t ≤ c) :
    FF (e.gain hd Z q L D) c (2+(32+1)+1) := by
  have s : FF (e.improve hd Z q L) c 2 := by
    unfold Badge.improve
    rw [←Lists.offsets_eq]
    exact Lists.offsets.choose (fun k => check hd z v r e k hc) (by omega)
  exact s.bind fun k => FF'.fixed (positionEC hd z x e.i e.j k (by omega))

end Gain
end Rank2.UniformForest.Interior
