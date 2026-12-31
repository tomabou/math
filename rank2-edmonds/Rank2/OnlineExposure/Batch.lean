import Rank2.OnlineExposure.Catalog
import Rank2.OnlineBatch.Keyed
import Rank2.OnlineInner.Supply

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExposure
open Online Internal Internal.Cut Expose Expose.Play Expose.Device OnlineInner Audit Expose.Polys 
variable {m d k L c a b : ℕ} {A B : Wire}
variable {K I J : Type} {N n l i w j u : ℕ} {D : Wire}


namespace Program

def siteIndex (θ : Pattern 6) (hd : Enough d) (i : Fin 6) : Fin d :=
  ⟨(θ i).val,lt_of_lt_of_le (θ i).isLt hd⟩

def gridEC (m k : ℕ) (J : Finset (Fin 6)) (θ : Pattern 6) (hd : Enough d) :
    EC (Device.grid m k J θ hd) permit 8 := by
  change EC (.tab (fun i : Fin 6 => if i ∈ J then .atIdx .fst (siteIndex θ hd i)
    else .lit false) : Code (Desk d m k) (Point 6)) permit 8
  emit_ec

def sliceEC (C : Catalog) (s : Slice m) (r : Term) (hr : r = recipeFor s.slot)
    (k : ℕ) (hd : Enough d) :
    EC (s.produce k hd) permit 32 :=
  (((gridEC m k s.active s.pattern hd).pair (matrixEC d k s.sites)).seq
    (coefficients C.D C.hD s.coord s.slot r hr)).up (by decide)

def batchEC (C : Catalog) (a : Lanes.Data m) (σ : Fin 6 → Fin m)
    (J : Finset (Fin 6)) (l : Fin 6) (k : ℕ) (hd : Enough d) :
    EC (Device.batch (C.layout a σ J l) k hd) permit 8 := by
  letI := keyed (C.length m) (C.length_eq m)
  letI := keyedList (C.length m) (C.length_eq m)
  have hi : Listing.fee (Fin (Device.count m)) = 1 := keyed_fee _ _
  unfold Device.batch
  refine (EC.fst.pair (EC.tab
    (fun i => sliceEC C _ _ (C.associated a σ J l i) k hd)
    (by unfold permit;omega))).up (by omega)

structure Engine where
  table : Catalog
  radix : ℕ
  min : 2 ≤ radix
  panel : UniformMM.Config

namespace Engine
variable (E : Engine)

noncomputable def pick (d m : ℕ) : Picker d m :=
  OnlineFast.avoidRows E.radix d (Device.count m) Device.degree

noncomputable def mult (m k : ℕ) : Book.Rebuild m k :=
  Ordinal.product E.panel (Bridge.size m) (Ax m) (Ax m) (Line k)

def pickEC (d m : ℕ) : EC (E.pick d m) permit 512 := by
  change EC (OnlineFast.avoidRows E.radix d (Device.count m) Device.degree) permit 512
  rw [←E.table.length_eq,←E.table.hD]
  exact OnlineFast.avoidRun E.min d (E.table.length m) E.table.D (by decide)

def multEC (m k : ℕ) : EC (E.mult m k) permit 0 :=
  Ordinal.mul E.panel (Bridge.size m) (by apply of_decide_eq_true;rfl)

def resetEC (d m k : ℕ) : EC (resetF d (E.mult m k)) permit 128 := by
  have r : EC (Book.rebuild (E.mult m k)) permit 64 := rebuildEC (E.multEC m k)
  emit_ec [r]

end Engine


end Program

end Rank2.OnlineExposure
