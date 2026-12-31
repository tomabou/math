import Rank2.UniformForest.Subtree
import Rank2.OnlineAssets.Program
import Rank2.OnlineLocal.Predict

set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open OnlineLocal

def matrixRows (k : ℕ) :
    EC (.matrix (I:=Unit) (J:=Line k) (fun _ i => .atIdx (.atIdx .snd i.1) i.2) :
      Code (Both (Inner.Data k) (Forecast.Rows k)) (Inner.Row k)) 256 12 := by
  emit_ec

@[macro_inline] def predicted (a : Fin k → Fin k) (ha : a = U.parent)
    (hc : 256 ≤ c) :
    EC (Inner.predicted U) c (2*price k+48) := by
  let q := Predict.create (f:=Inner.core k) (r:=Inner.col k) (c:=c) (b:=8) a
    (fun i j => by unfold Inner.core;emit_ec) (fun i j => by unfold Inner.col;emit_ec)
    (by omega)
  unfold Inner.predicted
  rw [←ha]
  exact (q.keep ((matrixRows k).mono hc le_rfl)).pad (by omega)

@[macro_inline] def feed (d : ℕ) (a : Fin k → Fin k) (ha : a = U.parent)
    (hc : 256 ≤ c) :
    EC (Inner.feed d U) c (2*price k+64) := by
  unfold Inner.feed
  have hp := predicted a ha hc
  have hk : EC (.tab (fun i => .addr (U.parent i)) :
      Code (Inner.Feed d k) (Table (Fin k) (Addr (Fin k)))) c 2 := by
    rw [←ha];emit_ec
  exact (EC.fst.pair (hk.pair ((EC.snd.seq hp).pair EC.snd))).pad (by omega)

@[macro_inline] def column (x : Reader q c b) (σ : Fin k → Fin m)
    (j : Channel p) (hc : b+256 ≤ c) :
    EC (.matrix (Inner.column q σ j)) c 4 := by
  exact EC.tab (fun i => EC.tab (fun _ => x.slot (.terminal (atLine σ i) j))
    (by simp only [Auto.feeUnit];omega)) (by simp only [Line,Auto.feeProd,Auto.feeUnit,Auto.feeFin];omega)

@[macro_inline] def block (x : Reader q c b) (σ : Fin k → Fin m)
    (hc : b+256 ≤ c) :
    EC (.matrix (Inner.block q σ)) c 4 := by
  exact EC.tab (fun i => EC.tab (fun j => x.slot (.core (atLine σ i) (atLine σ j)))
    (by simp only [Line,Auto.feeProd,Auto.feeFin];omega))
    (by simp only [Line,Auto.feeProd,Auto.feeFin];omega)

@[macro_inline] def fetch {E : Code A (Mat (Line k) (Line k))}
    (x : Reader q c b) (z : EC Z c a) (σ : Fin k → Fin m)
    (j : Channel p) (u : EC E c w) (hc : b+256 ≤ c) :
    EC (Inner.fetch Z q σ j E) c (a+w+6) :=
  (z.pair (u.pair (column x σ j hc))).pad (by omega)

end Rank2.UniformForest.Interior
