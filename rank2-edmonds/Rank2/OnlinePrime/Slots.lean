import Rank2.OnlinePrime.GuardScan
import Rank2.Prime.Verdict

/-!
Reply packets carry five addresses. Storing a position from Fin m
requires no allocation of a list of all m positions.
-/
set_option autoImplicit false
namespace Rank2.OnlinePrime
open Online
variable {A : Wire} {m c : ℕ}

@[macro_inline] def postProof (b : Bool) (f : Fin 5 → Fin m) (h : 2 ≤ c) :
    EC (Prime.post (A:=A) b f) c 3 := by
  exact (EC.flag b (by omega)).pair (EC.tab (fun i => EC.addr (f i) (by omega))
    (by change 0+1+1 ≤ c;omega))

@[noinline,nospecialize] def postEC (b : Bool) (f : Fin 5 → Fin m) (h : 2 ≤ c) :
    EC (Prime.post (A:=A) b f) c 3 where
  run _ _ := join (.step b 32) (Listing.collect (fun i => Run.step (f i) 32))
  ok := (postProof b f h).ok
  same := (postProof b f h).same

end Rank2.OnlinePrime

