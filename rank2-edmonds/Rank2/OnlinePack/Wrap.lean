import Rank2.OnlinePack.Access
import Rank2.OnlineLocal.Guard

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePack
open Online Online.Ordinal
open Forest Forest.Circuit Code
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable {α : Type} {u s v t p : ℕ} {l : List (Test α)} {q : Access A α s}

@[noinline,nospecialize] def assembleRun (q : Guard (Access A α s)) (e : Reads q.spec c t)
    (l : List (Test α)) (u : ℕ) (hc : 64+t ≤ c)
    {K : Type} [Field K] [DecidableEq K] (h : K → ℕ) (x : Online.Storage A K) :=
  (e.pack l u hc).run h x

@[noinline,nospecialize] def assemble (q : Guard (Access A α s)) (e : Reads q.spec c t)
    (l : List (Test α)) (u : ℕ) (hc : 64+t ≤ c) :
    EC (q.spec.pack l u) (c+1) 65 where
  run h x := assembleRun q e l u hc h x
  ok := fun h _ _ hx => (e.pack l u hc).ok h hx
  same := fun h g x => (e.pack l u hc).same h g x

@[macro_inline] def Reads.compile (e : Reads q c t) (l : List (Test α)) (u : ℕ)
    (hc : 64+t ≤ c) : EC (q.pack l u) (c+1) 65 :=
  Guard.call (P:=fun q => Reads q c t → EC (q.pack l u) (c+1) 65)
    (fun g e => assemble g e l u hc) q e

end Rank2.OnlinePack

