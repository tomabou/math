import Rank2.OnlineInner.Rotary

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Cut Internal.Sack Internal.Sack.Spin Internal.Surface
variable {m d k L c a b : ℕ} {A B : Wire}


namespace Rotation

namespace Frame
variable {p : Spin Payload}

@[macro_inline] def incoming (x : Frame p) (i j : Fin 8) (r : Fin 2) :
    Formula (p.incoming i j r) :=
  ((x.num none (vector i 0)).mul (x.num (vector i 0) (vector j r))).add
    ((x.num none (vector i 1)).mul (x.num (vector i 1) (vector j r)))

@[macro_inline] def outgoing (x : Frame p) (i j : Fin 8) (r : Fin 2) :
    Formula (p.outgoing i j r) :=
  ((x.num (vector j r) (vector i 0)).mul (x.num (vector i 0) none)).add
    ((x.num (vector j r) (vector i 1)).mul (x.num (vector i 1) none))

@[macro_inline] def sig (x : Frame p) (i j : Fin 8) :
    Formula (p.sig i j) :=
  ((x.incoming i j 0).mul (x.num (vector j 0) none)).add
    ((x.incoming i j 1).mul (x.num (vector j 1) none))

@[macro_inline] def cross (x : Frame p) : Formula p.cross :=
  ((x.sig 2 3).mul (x.sig 0 1)).sub ((x.sig 2 1).mul (x.sig 0 3))

@[macro_inline] def tag (x : Frame p) (i : Fin 8) (u : Plain.Ix) :
    Formula (p.tag i u) :=
  (x.num (vector i u.1) none).mul (x.num none (vector i u.2))

@[macro_inline] def tr (x : Frame p) (i j : Fin 8) (u : Plain.Ix) :
    Formula (p.trace i j u) :=
  (((x.num (vector j u.1) none).mul (x.incoming i j u.2)).sub
    ((x.outgoing i j u.1).mul (x.num none (vector j u.2)))).sub
      ((x.sig i j).mul (Formula.one u.1 u.2))

@[macro_inline] def mark (x : Frame p) (i j : Fin 8) (u v : Plain.Ix) :
    Formula (p.mark i j u v) :=
  ((x.tr i j u).mul (x.tag i v)).sub ((x.tag j u).mul (x.tr i i v))

def stage (r : Bool) : Frame (Spin.stage r) := by
  cases r
  · exact first
  · exact second

@[noinline,nospecialize] def feature (r : Bool) :
    ∀ e, Formula ((Spin.stage r).feature e)
  | .inl _ => (stage r).base
  | .inr (.inl _) => (stage r).sig 6 7
  | .inr (.inr (.inl u)) => (stage r).tag 6 u
  | .inr (.inr (.inr (u,v))) => (stage r).mark 6 7 u v

@[noinline,nospecialize] def stop : Formula Spin.second.cross := second.cross

def goal : ∀ e, Formula (Spin.objective e)
  | .inl _ => stop
  | .inr (r,c) => feature r c

end Frame

end Rotation

end Rank2.OnlineInner
