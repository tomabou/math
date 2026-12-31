import Rank2.UniformForest.BenchCycle
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
open Epoch
variable {f : Rates} {j : Design m n p} {X : Assets f d m p} {s : Lane m p}
    {r₀ : Registers A s d n} {M : Meso.Delay.Handler m n p s.delay}

open Queue UniformDense
open scoped Classical


open OnlineRename Link
variable {e : Departure s} {D : Swing e} {H : Draft.Shape e.flight.ledger}


open OnlineSchedule OnlineAssets
namespace Handover
variable {B₀ : Berth m p} {q u : Thin.Choice (Fin p)} {l : Thin.Choice (Line m)}
    {g : Curtain D.Z (Swing.pivot s l)}

open Swing 
universe u₀
variable {ι : Type u₀} {α : Type 1} {V : ι → Wire} {z : α → ι}
    {R : Flow A V} {N : ℕ}


open Space
variable {r : Link A e d n} {w : Code A (Expansion.Columns m p)}
    {i : Code A (Supply e q u)} {y : Code A (Extended s.I (Line m) l)}
    {k : Code A (Cup.Pair n D.Z (pivot s l))} {o : Code A g.wire}


open OnlineStrips
variable {F : Guard Rates} {J : Guard (Design m n p)}
set_option maxHeartbeats 860000
set_option maxRecDepth 15000

namespace Change
variable (q u : Thin.Choice (Fin p)) (l : Thin.Choice (Line m))
    (F : Guard Rates) (J : Guard (Design m n p))
    (o : Guard (Change A d m n p q u l))
    (v : Resident o.spec.s) (x : Locked o.spec.D.berth) (z₀ : Budget.Payment o.spec.D.H)
    (off : ℕ) (ho : off = o.spec.e.size)
    (b₀ : Baseline o.spec.r o.spec.w o.spec.i c a)
    (b₁ : EC o.spec.y c a)
    (h : Blueprint F.spec J.spec c t)
    (he : o.spec.s.delay+o.spec.e.size ≤ J.spec.block)
    (hc : tuning t a + 2*levels m ≤ c)
    (hc' : 4096 ≤ c)
    (hn : fuel m c ≤ N)



@[macro_inline] def finalise :
    GF (o.spec.D.refresh o.spec.r F.spec J.spec he o.spec.w o.spec.i o.spec.y)
      Drafted.view N (budget m a t) := by
  unfold Swing.refresh
  if hx : visible v F J q u l h then
    obtain ⟨h₀,h₁,h₂⟩ := (visible_iff (e:=o.spec.e) v F J q u l h).mp hx
    have h₃ := h₁.trans (Nat.mul_le_mul_left 4 J.spec.terms.bound)
    refine Contrast.install (e:=o.spec.e) v q u l h₂ h₃ ?_ ?_
    · intro j i piv hi
      rw [dite_eq_left (And.intro h₀ ⟨h₁,hi,h₂⟩)]
      exact renewGF q u l F J o v x z₀ off ho b₀ b₁ h he hc hc' hn j i piv h₀ h₁ hi
    · intro hi
      rw [dite_eq_right (fun H => hi H.2.2.1)]
      exact GF.fail.mono le_rfl (by unfold full;omega)
  else
    rw [dite_eq_right (fun H =>
      hx ((visible_iff (e:=o.spec.e) v F J q u l h).mpr ⟨H.1,H.2.1,H.2.2.2⟩))]
    exact GF.fail.mono le_rfl (by unfold budget full;omega)

@[noinline,nospecialize] def play
    (w₀ : K → ℕ) (y : Storage A K) :=
  (finalise q u l F J o v x z₀ off ho b₀ b₁ h he hc hc' hn).run w₀ y

@[noinline,nospecialize] def compiled :
    GF (o.spec.D.refresh o.spec.r F.spec J.spec he o.spec.w o.spec.i o.spec.y)
      Drafted.view N (budget m a t) where
  run w y := play q u l F J o v x z₀ off ho b₀ b₁ h he hc hc' hn w y
  ok := (finalise q u l F J o v x z₀ off ho b₀ b₁ h he hc hc' hn).ok
  same := (finalise q u l F J o v x z₀ off ho b₀ b₁ h he hc hc' hn).same

end Change

end Handover
end Rank2.UniformForest.Interior

