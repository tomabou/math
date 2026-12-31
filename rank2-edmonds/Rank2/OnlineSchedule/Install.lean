import Rank2.OnlineSchedule.Place
import Rank2.OnlineSchedule.Dimensions

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineSchedule
open Online Online.Ordinal
open Forest Forest.Epoch OnlineDelay MM
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t l : ℕ} {f : Rates} {j : Design m n p} {s : Bool}
    {h : Hardware} {β x : ℝ}

/-- The data needed at every call, before the online computation of widths.
The coefficients are fixed once for a given accuracy and a given band. -/
structure Kit (f : Rates) (h : Hardware) (s : Bool) (β x : ℝ) (c t : ℕ) where
  supply : Supply f c t
  engine : Hardware
  fixed : engine = h
  flag : Bool
  isSingle : flag = s
  pair : Pair β x

@[noinline,nospecialize] def installJob
    (g : Guard (Rates × Hardware × Bool × Design m n p))
    (k : Kit g.spec.1 g.spec.2.1 g.spec.2.2.1 β x c t)
    (a : ℕ) (v : Placed g.spec.2.1 g.spec.2.2.1 β x a l g.spec.2.2.2)
    (b d : ℕ) (hb : b = side (width m) β) (hd : d = side (width m) x) :
    Blueprint g.spec.1 g.spec.2.2.2 c t :=
  physical k.supply k.engine k.flag a
    (by rw [k.fixed,k.isSingle];exact v) b d hb hd

@[macro_inline] def install
    (k : Kit f h s β x c t) (a : ℕ) (v : Placed h s β x a l j)
    (z : ℕ × ℕ) (hz : z = (sizes k.pair m).val) :
    Blueprint f j c t :=
  Guard.call (P:=fun g : Rates × Hardware × Bool × Design m n p =>
    Kit g.1 g.2.1 g.2.2.1 β x c t → ∀ a,
    Placed g.2.1 g.2.2.1 β x a l g.2.2.2 → ∀ b d,
    b = side (width m) β → d = side (width m) x → Blueprint g.1 g.2.2.2 c t)
    installJob (f,h,s,j) k a v z.1 z.2 (congrArg Prod.fst (hz.trans (sizes_ok _ _).1))
    (congrArg Prod.snd (hz.trans (sizes_ok _ _).1))

end Rank2.OnlineSchedule

