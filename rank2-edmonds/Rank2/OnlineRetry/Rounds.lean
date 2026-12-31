import Rank2.OnlineRetry.Advance

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineRetry
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Secant Forest.Retry UniformForest
open OnlineAssets OnlinePack OnlineSecant UniformForest.Queue
open UniformDense (Post fill fill_ok)
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}
    {Y : Memory m p} {D : Depot A m (Channel p) Unit}
    {W : Support m} {L : Layout Y} {o : Ref Y}

open Travel (Rules Result)
@[noinline,nospecialize] def oneMore (hd : 15 ≤ d)
    (E : Guard (Engine d m (Channel p))) (Z : Guard (Code A (Point d)))
    (D : Guard (Depot A m (Channel p) Unit)) (Y : Guard (Memory m p))
    (F : Runner E.spec c) (g : EC Z.spec c t) (e : OnlinePile.Accessor D.spec c t)
    (v : Layout Y.spec) (l : Rules m p) (n u : ℕ) (hl : l.length ≤ 2*u)
    (hb : Budget c (t+2+2+4) n n N) (ih : Steps hd Y.spec E.spec Z.spec D.spec n u N t l r)
    (k : ℕ) (hk : k+(r+1) ≤ n+2) (s : ℕ) (z : History Y.spec k)
    {K : Type} [Field K] [DecidableEq K] (w : K → ℕ) (y : Storage (Both A (Point m)) K) :=
  (advance hd F g e v l n u hl hb ih k hk s z).run w y

@[noinline,nospecialize] def another (hd : 15 ≤ d)
    (E : Guard (Engine d m (Channel p))) (Z : Guard (Code A (Point d)))
    (D : Guard (Depot A m (Channel p) Unit)) (Y : Guard (Memory m p))
    (F : Runner E.spec c) (g : EC Z.spec c t) (e : OnlinePile.Accessor D.spec c t)
    (v : Layout Y.spec) (l : Rules m p) (n u : ℕ) (hl : l.length ≤ 2*u)
    (hb : Budget c (t+2+2+4) n n N) (ih : Steps hd Y.spec E.spec Z.spec D.spec n u N t l r) :
    Steps hd Y.spec E.spec Z.spec D.spec n u N t l (r+1) := by
  intro k hk s z
  exact ⟨oneMore hd E Z D Y F g e v l n u hl hb ih k hk s z,
    (advance hd F g e v l n u hl hb ih k hk s z).ok,
    (advance hd F g e v l n u hl hb ih k hk s z).same⟩


@[noinline,nospecialize] def rounds (hd : 15 ≤ d)
    (E : Guard (Engine d m (Channel p))) (Z : Guard (Code A (Point d)))
    (D : Guard (Depot A m (Channel p) Unit)) (Y : Guard (Memory m p))
    (F : Runner E.spec c) (g : EC Z.spec c t) (e : OnlinePile.Accessor D.spec c t)
    (v : Layout Y.spec) (l : Rules m p) (n u : ℕ) (hl : l.length ≤ 2*u)
    (hb : Budget c (t+2+2+4) n n N) :
    ∀ r, Steps hd Y.spec E.spec Z.spec D.spec n u N t l r :=
  Online.descend (P:=fun r => Steps hd Y.spec E.spec Z.spec D.spec n u N t l r)
    (fun _ _ _ _ _ => by rw [Retry.loop];exact FF'.fail.pad (by unfold grant;omega))
    (fun r ih => another hd E Z D Y F g e v l n u hl hb (fun k hk s z => ih () k hk s z))

@[macro_inline] def allRounds (hd : 15 ≤ d) (F : Runner E c) (g : EC Z c t)
    (e : OnlinePile.Accessor D c t) (v : Layout Y) (l : Rules m p) (n u : ℕ)
    (hl : l.length ≤ 2*u) (hb : Budget c (t+2+2+4) n n N) :
    ∀ r, Steps hd Y E Z D n u N t l r :=
  Guard.call (P:=fun E => Runner E c → ∀ r, Steps hd Y E Z D n u N t l r)
    (fun E F => Guard.call (P:=fun Z => EC Z c t → ∀ r, Steps hd Y E.spec Z D n u N t l r)
    (fun Z g => Guard.call (P:=fun D => OnlinePile.Accessor D c t →
      ∀ r, Steps hd Y E.spec Z.spec D n u N t l r)
    (fun D e => Guard.call (P:=fun Y => Layout Y →
      ∀ r, Steps hd Y E.spec Z.spec D.spec n u N t l r)
      (fun Y v => rounds hd E Z D Y F g e v l n u hl hb) Y v) D e) Z g) E F

end Rank2.OnlineRetry

