import Rank2.OnlinePost.Shape

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
namespace Rank2.OnlinePost
open Forest Forest.Epoch Forest.Circuit Online OnlineAssets OnlineSchedule
open UniformForest UniformForest.Interior
open scoped Classical

variable {n p m b k c t a d N l u w : ℕ} {A B : Wire}
    {f : Rates} {j : Design m n p} {X : Assets f d m p}
    {s : Lane m p} {e : Departure s} {r : Link A e d n}
    {q o : Thin.Choice (Fin p)}

open Link

structure Warp (A : Wire) (d m n p : ℕ) (q : Thin.Choice (Fin p)) where
  f : Rates
  X : Assets f d m p
  j : Design m n p
  s : Lane m p
  e : Departure s
  r : Link A e d n
  y : Code A (Top e q)

namespace Warp
abbrev Send (c t a N b : ℕ) (R : Warp A d m n p q) :=
  ∀ (_v : Trip R.e) (_u : Program R.X (actor c t) t)
    (_z : Blueprint R.f R.j (actor c t) t)
    (he : R.s.delay+R.e.size ≤ R.j.block) (_x : Files R.r (actor c t) a),
    EC R.y (actor c t) a → a ≤ 48 → stage c t ≤ N →
    Proceed d R.e R.f R.j (stage c t) (slots t) N b →
    GF (if Function.Injective (entry R.e q) then
        Link.shape R.r R.X R.j he R.y else .fail) viewScene N
      (b+shapeFee m t+4096*(m+1))

variable (G : Guard (Warp A d m n p q)) (v : Trip G.spec.e)
    (u : Program G.spec.X (actor c t) t)
    (z : Blueprint G.spec.f G.spec.j (actor c t) t)
    (he : G.spec.s.delay+G.spec.e.size ≤ G.spec.j.block)
    (x : Files G.spec.r (actor c t) a)
    (l₀ : EC G.spec.y (actor c t) a)
    (ha : a ≤ 48) (hn : stage c t ≤ N)
    (h : Proceed d G.spec.e G.spec.f G.spec.j (stage c t) (slots t) N b)

@[noinline,nospecialize] def run
    {K : Type} [Field K] [DecidableEq K]
    (hgt : K → ℕ) (y : Storage A K) :=
  (first v u z he x l₀ ha hn h).run hgt y

@[noinline,nospecialize] def request : Send c t a N b G.spec :=
  fun v u z he x l₀ ha hn h =>
    { run := run G v u z he x l₀ ha hn h
      ok := (first v u z he x l₀ ha hn h).ok
      same := (first v u z he x l₀ ha hn h).same }

@[macro_inline] def invoke {y : Code A (Top e q)} :
    Send c t a N b (q:=q) (A:=A) (d:=d) (n:=n) (m:=m) ⟨f,X,j,s,e,r,y⟩ :=
  Guard.call (P:=Send c t a N b) request ⟨f,X,j,s,e,r,y⟩

end Warp
end Rank2.OnlinePost
