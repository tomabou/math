import Rank2.OnlinePivot.Play
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
namespace Rank2.OnlinePivot
open Large Online PivotLocal
structure Crew (d n p m s : ℕ) where
  v : ℕ
  w : ℕ
  H : ℕ
  G : ℕ
  H' : ℕ
  k : ℕ
  t : ℕ
  P : Polynomial ℕ
  o : Team d n p m s v w H G H' k t P

variable {d n p m s c : ℕ}

@[noinline,nospecialize] def crewEC (w : Guard (Crew d n p m s))
    (f : RigEC w.spec.o.rig) (e : EC w.spec.o.search c 0)
    (hc : 4096 ≤ c) (i : ℕ) : EC (w.spec.o.play i) (c+18) 1 :=
  playEC (o:=w.spec.o) f e hc i

variable {v w H G J k t : ℕ} {P : Polynomial ℕ}

@[macro_inline] def teamEC (o : Team d n p m s v w H G J k t P)
    (f : RigEC o.rig) (e : EC o.search c 0) (hc : 4096 ≤ c) (i : ℕ) :
    EC (o.play i) (c+18) 1 :=
  Guard.call (P:=fun z : Crew d n p m s =>
      RigEC z.o.rig → EC z.o.search c 0 → EC (z.o.play i) (c+18) 1)
    (fun g r a => crewEC g r a hc i) ⟨v,w,H,G,J,k,t,P,o⟩ f e

end Rank2.OnlinePivot
