import Rank2.OnlineInner.View
import Rank2.Internal.Launch
import Rank2.Online.Descend

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Bridge
variable {m d k L c a b : ℕ} {A B : Wire}


@[macro_inline] def densePartEC {l : Code A (Layout m)} {σ : Fin 3 → SiteAddr A m}
    {F : Code A (Face m)} {u : ℕ}
    (p : EC F permit u) (e : EC l permit a) (f : ∀ i, EC (σ i) permit b)
    (h₁ : a+b+4 ≤ permit) (h₂ : u+32 ≤ permit) :
    EC (Read.part (Read.dense F) l σ) permit 16 := by
  emit_ec [p,e,f,@locateEC]

@[macro_inline] def denseChartEC {l : Code A (Layout m)} {r i j : SiteAddr A m}
    {F : Code A (Face m)} {u x y : ℕ}
    (p : EC F permit u) (e : EC l permit a)
    (hr : EC r permit b) (hi : EC i permit x) (hj : EC j permit y)
    (h₁ : a+b+x+y+4 ≤ permit) (h₂ : u+32 ≤ permit) :
    EC (Read.chart (Read.dense F) l r i j) permit 16 :=
  densePartEC p e (fun k => tripleEC hr hi hj k) (by omega) h₂

open Internal.Bridge.Scene
@[macro_inline] def sitesEC {P : Code A (Scene d m)}
    (e : EC P permit a) (i : Fin 3) :
    EC (sites P i) permit (a+10) := by
  refine Fin.cases ?_ (fun x => ?_) i
  · change EC ((slots P).seq .fst) _ _
    emit_ec [e]
  refine Fin.cases ?_ (fun y => ?_) x
  · change EC (((slots P).seq .snd).seq .fst) _ _
    emit_ec [e]
  refine Fin.cases ?_ (fun z => Fin.elim0 z) y
  change EC (((slots P).seq .snd).seq .snd) _ _
  emit_ec [e]

@[macro_inline] def siteCodeEC {P : Code A (Scene d m)}
    (e : EC P permit a) (i : Ax m) :
    EC (siteCode P i) permit (a+10) := by
  cases i with
  | none => exact sitesEC e 0
  | some j => exact (EC.addr j.1 (by decide)).up (Nat.zero_le _)

@[macro_inline] def sceneEC {P : Code A (Scene d m)} (e : EC P permit a)
    (h : 2*a+64 ≤ permit) : EC (chart P) permit 16 := by
  emit_ec [e,@sitesEC,@densePartEC]

def walkEC (m : ℕ) : ∀ n, EC (Rate.walk m n) permit 0 :=
  descend (P:=fun n => EC (Rate.walk m n) permit 0)
    (fun _ => by rw [Rate.walk];emit_ec)
    (fun n ih => by rw [Rate.walk];emit_ec [ih ()])

end Rank2.OnlineInner
