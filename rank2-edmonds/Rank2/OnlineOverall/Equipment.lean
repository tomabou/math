import Rank2.OnlineOverall.Raise

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Rank2.OnlineOverall
open Polynomial Online Forest Forest.Epoch OnlineAssets OnlineSchedule
open OnlinePhase (Evaluation)
variable {n p m b k q c t a d l L u v z : ℕ} {f : Rates}
    {H : Hardware} {β γ α ε η D : ℝ} {s : Bool}

/-- A single choice of resources at all problem sizes. The logical
stock contains every validity certificate in the specification.
The executable retains only closures and fixed parameters. -/
structure Equipment (l c t a b q : ℕ) where
  rates : Guard Rates
  stock : Stock rates.spec l c t a b
  code : Evaluation (multiplier c t a b) (t+b) q

theorem available (hc : OnlinePhase.Certified) (ha : OnlineAssets.Available η) :
    ∃ l c t a b q, ∃ u : Equipment l c t a b q, u.rates.spec.η = η := by
  obtain ⟨f,l,c,t,a,b,hf,⟨w⟩⟩ := ha
  obtain ⟨q,⟨e⟩⟩ := hc.implements (multiplier c t a b) (t+b)
  rw [← Guard.spec_wrap f] at hf w
  exact ⟨_,_,_,_,_,_,⟨Guard.wrap f,w,e⟩,hf⟩

namespace Equipment

variable (r : Equipment l c t a b q)

noncomputable def plans := r.stock.plans.spec

@[noinline,nospecialize] def numerics (ξ : Guard (ℝ × ℝ)) (h : Hardware) (s : Bool)
    (v : Pair ξ.spec.1 ξ.spec.2)
    (j : Guard (Design m n p)) (hs : Stage.Size d n p m l) (k : ℕ)
    (hj : Placed h s ξ.spec.1 ξ.spec.2 k L j.spec) :
    EC (OnlinePhase.phase (r.plans d m p hs.2.1 hs.2.2) j.spec)
      ((q+1)*limit (m+1)) ((q+1)*limit (m+1)) :=
  Guard.call (P:=fun T : Assets r.rates.spec d m p => Program T a b →
    EC (OnlinePhase.phase T j.spec) ((q+1)*limit (m+1)) ((q+1)*limit (m+1)))
    (fun T P => invoke ξ r.rates T j r.code P
      ⟨r.stock.supply,h,rfl,s,rfl,v⟩ k hj)
    (r.plans d m p hs.2.1 hs.2.2) (r.stock.program d m p hs.2.1 hs.2.2)

@[noinline,nospecialize] def station (ξ : Guard (ℝ × ℝ)) (h : Hardware) (s : Bool)
    (v : Pair ξ.spec.1 ξ.spec.2)
    (j : Guard (Design m 0 p)) (hp : p ≤ 4*width m) (hd : l*width m^2 ≤ d)
    (hj : Placed h s ξ.spec.1 ξ.spec.2 1 L j.spec) :
    OnlineLocal.StationRun.Works (OnlinePhase.step (r.plans d m p hp hd) j.spec)
      ((q+1)*limit (d+m+p+1)) ((q+1)*limit (d+m+p+1)) :=
  Guard.call (P:=fun T : Assets r.rates.spec d m p => Program T a b →
    OnlineLocal.StationRun.Works (OnlinePhase.step T j.spec)
      ((q+1)*limit (d+m+p+1)) ((q+1)*limit (d+m+p+1)))
    (fun T P => localStep ξ r.rates T j r.code P
      ⟨r.stock.supply,h,rfl,s,rfl,v⟩ hj)
    (r.plans d m p hp hd) (r.stock.program d m p hp hd)

end Equipment

end Rank2.OnlineOverall
