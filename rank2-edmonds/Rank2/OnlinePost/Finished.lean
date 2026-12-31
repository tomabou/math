import Rank2.OnlinePost.Finish

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1800000
namespace Rank2.OnlinePost
open Forest Forest.Epoch Forest.Circuit Online OnlineAssets OnlineSchedule
open UniformForest UniformForest.Interior
open scoped Classical

variable {n p m b k c t a d N l u w : ℕ} {A B : Wire}
    {f : Rates} {j : Design m n p} {X : Assets f d m p}
    {s : Lane m p} {e : Departure s} {r : Link A e d n}
    {q o : Thin.Choice (Fin p)}

open Link


structure Finished (A : Wire) (d m n p : ℕ) (q o : Thin.Choice (Fin p)) where
  f : Rates
  j : Design m n p
  s : Lane m p
  e : Departure s
  r : Link A e d n
  w : Code A (Expansion.Columns m p)
  y : Code A (Supply e q o)

namespace Finished
abbrev Callback (c t a N b : ℕ) (R : Finished A d m n p q o) :=
  ∀ (v : Trip R.e) (_z : Blueprint R.f R.j c t)
    (he : R.s.delay+R.e.size ≤ R.j.block) (_x : Files R.r c a)
    (packet : PacketView (q:=q) v), Budget.Payment packet.shape →
    EC R.w c a → EC R.y c a → Arrangement (finalMap R.e q o) →
    a ≤ 64 → 131072+64*t ≤ c → c ≤ N →
    Proceed d R.e R.f R.j c (slots t) N b →
    GF (Link.finish R.r R.f R.j he packet.shape R.w R.y)
      viewScene N (b+4096*(m+t+1))


variable (G : Guard (Finished A d m n p q o))
    (v : Trip G.spec.e) (z : Blueprint G.spec.f G.spec.j c t)
    (he : G.spec.s.delay+G.spec.e.size ≤ G.spec.j.block) (x : Files G.spec.r c a)
    (packet : PacketView (q:=q) v) (u : Budget.Payment packet.shape)
    (w : EC G.spec.w c a) (l₀ : EC G.spec.y c a)
    (g : Arrangement (finalMap G.spec.e q o))
    (ha : a ≤ 64) (hc : 131072+64*t ≤ c)
    (hn : c ≤ N) (h : Proceed d G.spec.e G.spec.f G.spec.j c (slots t) N b)

@[noinline,nospecialize] def run
    {K : Type} [Field K] [DecidableEq K] (hgt : K → ℕ) (y : Storage A K) :=
  (OnlinePost.finish v z he x packet u w l₀ g ha hc hn h).run hgt y

@[noinline,nospecialize] def request (G : Guard (Finished A d m n p q o)) :
    Callback c t a N b G.spec :=
  fun v z he x packet u w l₀ g ha hc hn h =>
    { run := run G v z he x packet u w l₀ g ha hc hn h
      ok := (OnlinePost.finish v z he x packet u w l₀ g ha hc hn h).ok
      same := (OnlinePost.finish v z he x packet u w l₀ g ha hc hn h).same }

@[macro_inline] def invoke {w₀ : Code A (Expansion.Columns m p)}
    {i : Code A (Supply e q o)} :
    Callback c t a N b (q:=q) (o:=o) (A:=A) (d:=d) (n:=n) (m:=m) ⟨f,j,s,e,r,w₀,i⟩ :=
  Guard.call (P:=Callback c t a N b) request ⟨f,j,s,e,r,w₀,i⟩

end Finished
end Rank2.OnlinePost
