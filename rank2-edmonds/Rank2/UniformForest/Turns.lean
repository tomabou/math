import Rank2.UniformForest.Pulse

/-! Both finite traversals and the main scan. The additive budget is
linear even ignoring the actual field-machine execution cost. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Rank2.UniformForest.Scan
open Forest.Bfs Forest.Bfs.Device Online
variable {A : Wire} {m d j : ℕ}

def arrange (m : ℕ) [NeZero d] (l : List (Fin d)) :
    EC (Device.arrange (m:=m) l) 1024 (33*l.length+32) :=
  descendList (P:=fun q => EC (Device.arrange (m:=m) q) 1024 (33*q.length+32))
    (fun _ => by rw [Device.arrange]; exact blank m d)
    (fun i q ih => by
      rw [Device.arrange,List.length_cons]
      exact ((ih ()).keep (install m i)).mono le_rfl (by omega)) l

def initial (m d : ℕ) [NeZero d] :
    EC (Device.initial m d) 1024 (33*d+80) := by
  have ht : EC (Code.pair
      (Code.pair Code.fst (Code.seq Code.snd Code.snd))
      (Code.pair (Code.seq Code.snd Code.fst) (Code.seq Code.fst (Device.initialBoard m))) :
      Code (Both (Input m d) (Links m d)) (Context m d)) 1024 46 := by
    emit_ec [initialBoard]
  exact ((arrange m (List.finRange d)).keep ht).mono le_rfl (by rw [List.length_finRange];omega)

def ticks (m d : ℕ) [NeZero m] (k : ℕ) :
    EC (Device.ticks m d k) 1024 (65*k+1) :=
  descend (P:=fun j => EC (Device.ticks m d j) 1024 (65*j+1))
    (fun _ => by rw [Device.ticks];exact EC.arg)
    (fun j ih => by
      rw [Device.ticks]
      exact ((ih ()).seq (tick m d)).mono le_rfl (by omega)) k

def program (m d : ℕ) [NeZero m] [NeZero d] :
    EC (Device.program m d) 1024 (130*m+98*d+88) := by
  have ht : EC ((Device.now m d).seq Code.fst) 1024 5 := by emit_ec
  exact ((initial m d).seq ((ticks m d (steps m d)).seq ht)).mono le_rfl (by unfold steps;omega)

def search : (m : ℕ) → EC (Device.search m) 1024 (326*m+88)
  | 0 => by
    rw [Device.search]
    exact (EC.tab (a:=1) (c:=1024) fun i => Fin.elim0 i).mono le_rfl (by decide)
  | m+1 => by
    rw [Device.search]
    exact (program (m+1) _).mono le_rfl (by omega)

end Rank2.UniformForest.Scan
