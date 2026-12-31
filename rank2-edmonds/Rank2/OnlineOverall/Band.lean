import Rank2.OnlineOverall.Startup

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Rank2.OnlineOverall
open Polynomial Online Forest Forest.Epoch OnlineAssets OnlineSchedule
open OnlinePhase (Evaluation)
variable {n p m b k q c t a d l L u v z : ℕ} {f : Rates}
    {H : Hardware} {β γ α ε η D : ℝ} {s : Bool}

abbrev Schedule (α γ : ℝ) := ∀ (m n p k : ℕ), n ≤ 4*width m → p ≤ 4*width m →
    MM.side (width m) α ≤ k → k ≤ MM.side (width m) γ → Design m n p

abbrev BandPlaced (j : Schedule α γ) (h : Hardware) (β : ℝ) (L : ℕ) :=
  ∀ m n p k hn hp hk hu, Placed h false β γ k L (j m n p k hn hp hk hu)

def Within (α γ : ℝ) (d n p m k l : ℕ) :=
  Stage.Size d n p m l ∧ MM.side (width m) α ≤ k ∧ k ≤ MM.side (width m) γ

namespace Equipment
variable (r : Equipment l c t a b q)
noncomputable def band (j : Schedule α γ) : OnlineMeso.Band := by
  classical
  exact fun d n p m k =>
    if h : Within α γ d n p m k l then
      OnlinePhase.phase (r.plans d m p h.1.2.1 h.1.2.2) (j m n p k h.1.1 h.1.2.1 h.2.1 h.2.2)
    else .seq .snd .fst

theorem band_eq (j : Schedule α γ) (hs : Stage.Size d n p m l)
    (hk : MM.side (width m) α ≤ k) (hu : k ≤ MM.side (width m) γ) :
    r.band j d n p m k =
    OnlinePhase.phase (r.plans d m p hs.2.1 hs.2.2) (j m n p k hs.1 hs.2.1 hk hu) := by
  have h : Within α γ d n p m k l := ⟨hs,hk,hu⟩
  simp only [band,dite_eq_left h]

@[noinline,nospecialize] def bandRun (τ : Guard ℝ) (ξ : Guard (ℝ × ℝ)) (v : Pair ξ.spec.1 ξ.spec.2)
    (h : Hardware) (j : Guard (Schedule τ.spec ξ.spec.2)) (w : BandPlaced j.spec h ξ.spec.1 L) :
    OnlineMeso.BandEC (r.band j.spec) l (q+1) τ.spec ξ.spec.2 := by
  intro d n p m k hs hk hu
  rw [r.band_eq j.spec hs hk hu,← Guard.spec_wrap (j.spec m n p k hs.1 hs.2.1 hk hu)]
  exact r.numerics ξ h false v (Guard.wrap _) hs k
    (L:=L) (by rw [Guard.spec_wrap];exact w ..)

end Equipment

end Rank2.OnlineOverall
