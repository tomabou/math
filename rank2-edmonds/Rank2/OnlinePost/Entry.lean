import Rank2.OnlinePost.Overflow
import Rank2.OnlinePost.Up

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000
namespace Rank2.OnlinePost
open Forest Forest.Epoch Forest.Circuit Online OnlineAssets OnlineSchedule
open UniformForest UniformForest.Interior
open scoped Classical

variable {n p m b k c t a d N l u w : ℕ} {A B : Wire}
    {f : Rates} {j : Design m n p} {X : Assets f d m p}
    {s : Lane m p} {e : Departure s} {r : Link A e d n}
    {q o : Thin.Choice (Fin p)}

open Link
structure Entry (A : Wire) (d m n p : ℕ) where
  f : Rates
  j : Design m n p
  s : Lane m p
  e : Departure s
  r : Link A e d n

namespace Entry

abbrev Open (c t : ℕ) (R : Entry A d m n p) :=
  ∀ (_v : Trip R.e) (_z : Blueprint R.f R.j c t) (_x : Files R.r c 32)
    (he : R.s.delay+R.e.size ≤ R.j.block), 131072 ≤ c →
    FF (Link.up R.f R.j R.r he) c (Rows.fee t)

variable (G : Guard (Entry A d m n p))
    (v : Trip G.spec.e) (z : Blueprint G.spec.f G.spec.j c t)
    (x : Files G.spec.r c 32)
    (he : G.spec.s.delay+G.spec.e.size ≤ G.spec.j.block)
    (hc : 131072 ≤ c)

@[noinline,nospecialize] def run
    {K : Type} [Field K] [DecidableEq K] (hgt : K → ℕ) (y : Storage A K) :=
  (Rows.up v z x he hc (by decide)).run hgt y

@[noinline,nospecialize] def request : Open c t G.spec :=
  fun v z x he hc =>
    { run := run G v z x he hc
      ok := (Rows.up v z x he hc (by decide)).ok
      same := (Rows.up v z x he hc (by decide)).same }

@[macro_inline] def invoke :
    Open c t (A:=A) (d:=d) (m:=m) (n:=n) (p:=p) ⟨f,j,s,e,r⟩ :=
  Guard.call (P:=Open c t) request ⟨f,j,s,e,r⟩

end Entry
end Rank2.OnlinePost
