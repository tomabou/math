import Rank2.Forest.Refresh
import Rank2.Auto.Emit
import Rank2.UniformForest.Detect

/-! Evaluate the linear-size list of quadratic nonvanishing conditions. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Online Forest TwoCode PredictionCode Fast
namespace Activation
open Forest.Activation
variable {A : Wire} {d c : ℕ}
    {D E : Access A m}

structure Lens (D : Access A m) (c b : ℕ) where
  vertex : ∀ i j, EC (D.vertex i j) c b
  ancestor : ∀ i j, EC (D.ancestor i j) c b
  down : ∀ i j k, EC (D.down i j k) c b
  up : ∀ i j k, EC (D.up i j k) c b

@[macro_inline] def signal (e : Lens D c b) (f : Lens E c b) (hc : 2*b+16 ≤ c)
    (i : Fin m) (j : Fin 4) (k : Fin 3) :
    EC (signals D E i j k) c (b+6) := by
  unfold signals
  simp only [ite_apply]
  emit_ec [e.vertex,f.vertex,e.ancestor,f.ancestor,e.down,e.up]

@[macro_inline] def batch (e : Lens D c b) (f : Lens E c b) (hc : 2*b+16 ≤ c) :
    EC (prepare D E) c 2 :=
  EC.tab (fun i => EC.tab (signal e f hc (finProdFinEquiv.symm i).1
    (finProdFinEquiv.symm i).2) (by change b+6+1+1 ≤ c;omega))
    (by change 1+1+1+1 ≤ c;omega)


structure Pairing (src : Wire) (m : ℕ) where
  first : Access src m
  second : Access src m

def Packing (c b : ℕ) (l : Pairing A m) :=
  Lens l.first c b → Lens l.second c b → 2*b+16 ≤ c →
  EC (prepare l.first l.second) c 2

@[noinline] def emit (c b : ℕ) (x : Guard (Pairing A m)) : Packing c b x.spec :=
  fun e f h => batch e f h

@[macro_inline] def prepareEC (e : Lens D c b) (f : Lens E c b) (hc : 2*b+16 ≤ c) :
    EC (prepare D E) c 2 :=
  Guard.call (P:=Packing c b) (emit c b) (Pairing.mk D E) e f hc

variable {z : Code A (Point d)} {q : Avoid d (m*4) 2}
    {f : Bank A (Line m) (Line m)} {B R : Bank A (Line m) Unit}

@[macro_inline] def setup (a : Fin m → Fin m) (ef : ∀ i j, EC (f i j) c b)
    (eB : ∀ i j, EC (B i j) c b) : Lens (Forecast.setup a f B) c (b+2) where
  vertex _ _ := by emit_ec [eB]
  ancestor _ _ := by emit_ec [eB]
  down _ _ _ := by emit_ec [ef]
  up _ _ _ := by emit_ec [ef]

@[macro_inline] def moveRun (a : Fin m → Fin m) (ez : EC z c b)
    (ef : ∀ i j, EC (f i j) c b) (eB : ∀ i j, EC (B i j) c b)
    (eR : ∀ i j, EC (R i j) c b) (eq : EC q c 512)
    (hc : 2*b+24 ≤ c) : EC (move a z f B R q) c (b+524) := by
  exact (EC.keep (EC.tab (fun i => EC.addr (a i) (by omega))
    (by change 0+1+1 ≤ c;omega)) (((EC.fst.seq ez).pair
    (prepareEC (setup a ef eB) (setup a ef eR) (by omega))).seq eq)).up (by
      change 1+1+(1+b+1+2+1+512+1)+1 ≤ b+524
      omega)

end Activation
end Rank2.UniformForest
