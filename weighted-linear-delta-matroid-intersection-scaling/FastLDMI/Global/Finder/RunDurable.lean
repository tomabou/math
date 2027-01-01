import FastLDMI.Global.Finder.Tracking
import FastLDMI.Global.Sprint.Cycle

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Global.Sprint
open Numeric Distance Arbor Tier Polar Gliding Gliding.Canopy
noncomputable section
variable {T W I V K : Type} [Field K] [Fintype T] [Fintype I] [Fintype V]
  [DecidableEq T] [DecidableEq W] [DecidableEq I] [DecidableEq V]
  {B : Numeric.Tree T W} {P : Finset W} {S : Chart T I K}
  {U U' : Store (Axes T I) K} {D : MatrixD (Axes T I) W}
  {A G L : Square T I K} {x y : Store V K} {p : Motion.Decision V K}
  {m N n d j : ℕ} {k : ℤ} {R : V → Prop}
  {X Y H C : Matrix V V K} {M : Polar.Change V K} {Q : Arbor.Input V K}
  {a : Axis W} {v : Axis V} {ε γ : ℝ} {β : MM.Bank}

variable [DecidableEq K]

open FastLDMI.Global.Finder.Path (path Loss path_advance)

open Pulse

variable {v₀ : Axis (Axes T I)} {δ : W → ℕ}

theorem retouch_durable (f : Flight.Fleet β ε γ) (u : 0 < v.len) (r : v.len ≤ N)
    (t : Arbor.Forest Q All x X) (h : Alt Q.mat) (q : Loose n 2 x) (Y : Matrix V V K) :
    TrackLoss x 2 (retouch v β (x,Y)).val := by
  obtain ⟨M,g,_⟩ := Tier.enter t h
  have k := Flight.Fits f r (d:=2) (by omega)
  rw [show Numeric.Dispatch.root 2 = 2 by norm_num [Numeric.Dispatch.root]] at k
  have e : Tier.Sectional.Closed x.m (· ∈ (univ : Finset V)) :=
    fun {_ _} _ => iff_of_true (mem_univ _) (mem_univ _)
  simp only [retouch,bind_val,Pulse.fst,Pulse.snd,ref_val,reorient_val,Pulse.join]
  exact Layering.orient_durable k g e q (by decide)

theorem run_durable (f : Flight.Fleet β ε γ) (u : 0 < v₀.len) (r : v₀.len ≤ N)
    (t : Axis T) (a : Axis W) (h : SetUp B S D U)
    (init : ∃ L, Forest (plant S) All U L ∧ G = Table.inBasis L (-(plant S).mat))
    (c : Tier.Normal (allRows T I) .empty All U)
    (e : δ = duration P 1) (legal : B.Legal δ)
    (safe : ∀ v ∈ P, ∀ g, B.AtGap S v g → 2 ≤ g) :
    TrackLoss U 4 (run t a v₀ β (work B U G S.live P)).val := by
  obtain ⟨p,w⟩ := phase v₀ h init c e legal safe
  obtain ⟨_,o⟩ := h.ready
  obtain ⟨X,q,_⟩ := w.realized
  have r' := retouch_durable f u r q o.alt w.loose (plain v₀ (work B U G S.live P)).2
  subst δ
  have l := twice_legal legal
  rw [double_duration] at l
  have z := iterate_loss v₀ h init c l (by simpa using safe)
  exact fun i => (z i).trans (r' i)

end
end FastLDMI.Global.Sprint
