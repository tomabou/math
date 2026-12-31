import Rank2.UniformForest.Turns
import Rank2.Forest.BfsFile

/-! Lift the sparse program into the online machine. The physical
input is one packed vector, not a graph predicate or a function. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Rank2.UniformForest.Scan
open Forest.Bfs Forest.Bfs.Device Online
variable {A : Wire} {m d j : ℕ}

def load (A : Wire) (x : Vector (Cell m) m) :
    EC (Device.load (A:=A) (fun i => x.get i)) 1024 16 := by emit_ec

def single (v : Fin m) :
    EC (Device.single v) 1024 64 := by emit_ec

def reverse (m : ℕ) :
    EC (Device.reverse m) 1024 16 := by emit_ec

def issue (m : ℕ) : EC (Device.issue m) 1024 2 := by
  unfold Device.issue
  refine EC.tab (a:=81) (fun i => ?_) (by change 81+1+1 ≤ 1024;decide)
  cases finSumFinEquiv.symm i with
  | inl v => exact (single v).mono le_rfl (by decide)
  | inr v => exact (single v).seq (reverse m)

def fresh (m : ℕ) :
    EC (Device.fresh m) 1024 16 := by emit_ec

def append (v : Fin m) :
    EC (Device.append v) 1024 64 := by emit_ec

def collect (l : List (Fin m)) :
    EC (Device.collect l) 1024 (65*l.length+16) :=
  descendList (P:=fun q => EC (Device.collect q) 1024 (65*q.length+16))
    (fun _ => by rw [Device.collect];exact fresh m)
    (fun v q ih => by
      rw [Device.collect,List.length_cons]
      exact ((ih ()).keep (append v)).mono le_rfl (by omega)) l

def solve (A : Wire) (x : Vector (Cell m) m) :
    EC (Device.solve (A:=A) (fun i => x.get i)) 1024 (400*m+144) := by
  exact ((load A x).seq
    ((EC.arg.pair ((issue m).seq (search m))).seq (EC.snd.pair (collect (List.finRange m))))).mono
    le_rfl (by rw [List.length_finRange];omega)

end Rank2.UniformForest.Scan
