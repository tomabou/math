import Rank2.OnlineExposure.Labels
import Rank2.OnlineExposure.Handoff
import Rank2.OnlineInner.Orders

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExposure
open Online Internal Internal.Cut Audit Audit.Grow OnlineInner
variable {m d k L c a b : ℕ} {A B : Wire}
variable {K I J : Type} {N n l i w j u : ℕ} {D : Wire}


namespace Search

def tick (o : Fin m) : EC (Grow.next o) basic 32 := by emit_ec [@EC.scan]

theorem tick_floor (o : Fin m) : AtLeast (Grow.next o) 1 := suffix_floor test_floor

def search (o : Fin m) : ∀ k, EC (Grow.sweep o k) permit 32 :=
  descend (P:=fun k => EC (Grow.sweep o k) permit 32)
    (fun _ => by rw [Grow.sweep];emit_ec)
    (fun _ ih => by
      rw [Grow.sweep]
      exact keepStep (ih ()) (tick o) (tick_floor o))

def parents (o : Fin m) : EC (Grow.parents o) permit 64 := by
  emit_ec [@search]

@[macro_inline] def boundaryRaw (o : Fin m) (b : Bool) : EC (Grow.find o b) permit 64 := by
  emit_ec [@EC.scan]

@[noinline,nospecialize] def boundaryEval (o : Fin m) (b : Bool)
    {K : Type} [Field K] [DecidableEq K] (h : K → ℕ) (x : Online.Storage (CutInput m) K) :=
  (boundaryRaw o b).run h x

@[noinline,nospecialize] def boundary (o : Fin m) (b : Bool) : EC (Grow.find o b) permit 64 where
  run h x := boundaryEval o b h x
  ok := fun h _ _ hx => (boundaryRaw o b).ok h hx
  same := fun h z x => (boundaryRaw o b).same h z x

def proceed (i : Fin m) : EC (Grow.proceed i) basic 0 := by emit_ec

def trail (m : ℕ) : ∀ n (hn : n ≤ m), EC (Grow.route m n hn) permit 64 :=
  descend (P:=fun k => ∀ h : k ≤ m, EC (Grow.route m k h) permit 64)
    (fun _ _ => by rw [Grow.route];emit_ec)
    (fun n ih hn => by
      rw [Grow.route]
      exact keepStep (ih () (by omega)) (proceed ⟨n,hn⟩) test_floor)

def parent (p : Grow.Parent m) : EC (Dispatch.load A p) permit 4 := by emit_ec

end Search

end Rank2.OnlineExposure
