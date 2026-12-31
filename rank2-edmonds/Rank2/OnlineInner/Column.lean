import Rank2.OnlineInner.Gate
import Rank2.OnlineInner.Orders

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Cut
variable {m d k L c a b : ℕ} {A B : Wire}


@[macro_inline] def serialEC {len : Code A Index} {p : Fin m → Code A Flag}
    (e : EC len permit a) (f : ∀ i, EC (p i) permit b) (n l : ℕ)
    (h : n+l=m) (hc : a+b+32 ≤ permit) : EC (serial len p n l h) permit 0 :=
  descend (P:=fun t => ∀ n (g : n+t=m), EC (serial len p n t g) permit 0)
    (fun _ _ _ => by rw [serial];emit_ec)
    (fun t ih n g => by
      rw [serial]
      emit_ec [e,f,ih ()]) l n h

def columnEC (d : ℕ) (v : Fin m) :
    EC (columnTest (Gate.cross d m) v) permit 0 := by
  emit_ec [accessTest,@serialEC]

@[macro_inline] def searchEC {p : Fin m → Code A Flag}
    (o : Fin m) (e : ∀ i, EC (p i) permit 0) :
    EC (challenge o p (List.finRange m)) permit 8 :=
  OnlineLocal.rangeLoop m
    (P:=fun l => EC (challenge o p l) permit 8)
    (fun _ => by rw [challenge];emit_ec)
    (fun i _ ih => by rw [challenge];emit_ec [e,ih ()])

def examineEC (d : ℕ) (o : Fin m) :
    EC (examine (Gate.cross d m) o) permit 128 := by
  emit_ec [@columnEC,@searchEC,packEC]

def colorEC (d : ℕ) (i : Fin m) :
    EC (color (Gate.cross d m) i) permit 0 := by
  emit_ec [accessTest]

theorem color_floor (d : ℕ) (i : Fin m) : AtLeast (color (Gate.cross d m) i) 1 := by
  intro K _ _ h x
  unfold color
  dsimp only
  rw [Code.run]
  simp only [Run.bind_work,Run.step]
  omega

end Rank2.OnlineInner
