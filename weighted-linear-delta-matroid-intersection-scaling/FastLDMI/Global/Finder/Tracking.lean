import FastLDMI.Global.Finder.Moved
import FastLDMI.Global.Sprint.Track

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

def TrackLoss (x : Store V K) (d : ℕ) (z : Pair V K) := ∀ i, Loss d
  (path univ x i) (path univ z.1 i)

theorem Tracks.loss {z : Pair V K} {t : Finset V} (v : Axis V)
    (q : Tracks n Q x d z) (w : TrackLoss x d z) (alt : Alt Q.mat) (a : Arbor.Active Q z.1 t k)
    (b : FastLDMI.Motion.Stopped z.1.m (tight z.1.q z.1.B) t) :
    TrackLoss x (d+1) (tick v (Q.mate,z,t)) := by
  obtain ⟨⟨L,f,e⟩,l,r⟩ := q
  have h := Arbor.Code.change v f alt a b (f.unit_stride (Arbor.Code.plan v f alt a b))
  intro i
  rw [Nat.cast_add,Nat.cast_one]
  exact (w i).trans (path_advance h i)

theorem iterate_loss (v : Axis (Axes T I)) (h : SetUp B S D U)
    (init : ∃ L, Forest (plant S) All U L ∧ G = Table.inBasis L (-(plant S).mat))
    (c : Tier.Normal n .empty All U)
    (legal : (twice B).Legal (duration P d))
    (safe : ∀ v ∈ P, ∀ g, B.AtGap S v g → (d:ℤ) ≤ g) :
    TrackLoss U d (iterate v (movers B S P) mate (U,G) d) := by
  induction d with
  | zero =>
    intro i; rw [Nat.cast_zero]; exact Loss.refl _
  | succ d ih =>
    have ℓ := legal_le legal (duration_le (Nat.le_succ _))
    have z (v : W) (p : v ∈ P) (g : ℤ) (e : B.AtGap S v g) : (d:ℤ) < g := by
      have := safe v p g e
      omega
    have j := h.constant v ℓ (fun i w g r => (z _ w g r).le)
    have a := h.ahead j
    obtain ⟨M,o⟩ := j.1
    rw [← duration_add] at legal
    have w := a.sync (k:=d) (P:=P) (fun _ y => if_pos y)
    have q := o.stopped (clean_next (legal_right legal))
      (a.strict (fun i p g r => by rw [duration,if_pos p]; exact z _ p g r))
    rw [iterate]
    exact (tracks v h init c ℓ (fun i w g r => (z _ w g r).le)).loss v
      (ih ℓ (fun i w g r => (z _ w g r).le)) o.alt
      (by rw [iterate_first]; exact Distance.active w)
      (by rw [iterate_first]; exact q)


end
end FastLDMI.Global.Sprint
