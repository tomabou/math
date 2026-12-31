import Rank2.OnlineBristle.Admit
import Rank2.Meso.Read
import Rank2.Online.Access

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineBristle
open Online Online.Ordinal
open Forest Forest.Space UniformForest UniformForest.Queue Internal Code
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable {p : ℕ} {Y : Memory m p} {D : Sheet m}
    {y : Code A (Forecast.Rows m)} {q : Bank A I (Line m)}

def representative (D : Sheet m) (j : Line m) : Line m :=
  if on D j.1 then
    let r := D.read (Queue.root D j.1)
    if r.selected then r.pivot else j
  else j

theorem representative_eq (hD : Describes D Y) (j : Line m) :
    representative D j = Meso.Cache.rep Y j := by
  unfold representative Meso.Cache.rep on
  rw [hD.live]
  by_cases h : Y.forest.active j.1 = true
  · simp only [ite_eq_left h,dite_eq_left h,node hD _ h,hD.selected,hD.pivot]
  · rw [ite_eq_right h,dite_eq_right h]

def gate (D : Sheet m) (q : Bank A I (Line m)) (y : Code A (Forecast.Rows m))
    (i : I) (j : Line m) : Code A Scalar :=
  if on D j.1 then
    let r := D.read (Queue.root D j.1)
    let k := r.pivot
    if r.selected then
      .sub (q i j) (.mul (.divide (q i k) (.atIdx (.atIdx y k.1) k.2))
        (.atIdx (.atIdx y j.1) j.2))
    else q i j
  else .lit false

theorem gate_eq (hD : Describes D Y) (i : I) (j : Line m) :
    gate D q y i j = Forecast.project Y.cover q y i j := by
  unfold gate Forecast.project on
  rw [hD.live]
  by_cases h : Y.forest.active j.1 = true
  · simp only [ite_eq_left h,dite_eq_left h,node hD _ h,hD.selected,hD.pivot]
  · rw [ite_eq_right h,dite_eq_right h]

@[macro_inline] def gateEC (D : Sheet m) (hq : ∀ i j, EC (q i j) c b)
    (hy : EC y c a) (hc : b+a+2 ≤ c) (i : I) (j : Line m) :
    EC (gate D q y i j) c (b+2) := by
  if h : on D j.1 then
    let r := D.read (Queue.root D j.1)
    let k := r.pivot
    rw [gate,ite_eq_left h]
    dsimp only
    if h' : r.selected then
      rw [ite_eq_left h']
      let u := (hy.atIdx k.1 (by omega)).atIdx k.2 (by omega)
      let v := (hy.atIdx j.1 (by omega)).atIdx j.2 (by omega)
      let s := (hq i k).divide u (by omega)
      exact ((hq i j).sub (s.mul v (by omega)) (by omega)).mono le_rfl (by omega)
    else
      rw [ite_eq_right h']
      exact (hq i j).mono le_rfl (by omega)
  else
    rw [gate,ite_eq_right h]
    exact (EC.lit false (by omega)).mono le_rfl (by omega)

@[macro_inline] def projectEC (D : Sheet m) (hD : Describes D Y)
    (hq : ∀ i j, EC (q i j) c b) (hy : EC y c a) (hc : b+a+2 ≤ c)
    (i : I) (j : Line m) :
    EC (Forecast.project Y.cover q y i j) c (b+2) := by
  rw [← gate_eq hD]
  exact gateEC D hq hy hc i j

end Rank2.OnlineBristle

