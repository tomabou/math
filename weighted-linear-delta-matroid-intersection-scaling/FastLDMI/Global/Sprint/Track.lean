import FastLDMI.Global.Sprint.Cells
import FastLDMI.Distance.Execute

/-! # Synchronizing the basis, full matrix and physical price trace -/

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

def iterate (v : Axis V) (t : Finset V) (m : V → V)
    (z : Pair V K) : ℕ → Pair V K
  | 0 => z
  | n+1 => tick v (m,iterate v t m z n,t)

structure Tracks (n : ℕ) (Q : Arbor.Input V K) (x : Store V K)
    (d : ℕ) (z : Pair V K) : Prop where
  realized : ∃ L, Forest Q All z.1 L ∧ z.2 = Table.inBasis L (-Q.mat)
  loose : Loose n d z.1
  budget : Meter.Shift univ x z.1 d

theorem Tracks.step {z : Pair V K} {t : Finset V} (v : Axis V)
    (q : Tracks n Q x d z) (alt : Alt Q.mat) (a : Arbor.Active Q z.1 t k)
    (b : FastLDMI.Motion.Stopped z.1.m (tight z.1.q z.1.B) t) :
    Tracks n Q x (d+1) (tick v (Q.mate,z,t)) := by
  obtain ⟨⟨L,f,e⟩,l,r⟩ := q
  have h := Arbor.Code.change v f alt a b (f.unit_stride (Arbor.Code.plan v f alt a b))
  refine ⟨⟨_,h.advance,?_⟩,next h l,?_⟩
  · change update Q.mate z.1 (Arbor.Code.chosen v z.1 t) z.2 = _
    rw [e,update_ok h]
  rw [Nat.cast_add,Nat.cast_one]
  exact r.trans (fun i _ j _ => Meter.advance_le h i j)

theorem iterate_first (v : Axis (Axes T I)) (x : Store (Axes T I) K)
    (t : Finset (Axes T I)) (H : Square T I K) (d : ℕ) :
    (iterate v t mate (x,H) d).1 = Distance.walk v x t d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [iterate,Distance.walk,←ih]
    rfl

theorem tracks (v : Axis (Axes T I)) (h : SetUp B S D U)
    (init : ∃ L, Forest (plant S) All U L ∧ G = Table.inBasis L (-(plant S).mat))
    (c : Tier.Normal n .empty All U)
    (legal : (twice B).Legal (duration P d))
    (safe : ∀ v ∈ P, ∀ g, B.AtGap S v g → (d:ℤ) ≤ g) :
    Tracks n (plant S) U d (iterate v (movers B S P) mate (U,G) d) := by
  induction d with
  | zero =>
    exact ⟨init,initial c,by rw [Nat.cast_zero]; exact Meter.Shift.refl univ U⟩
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
    exact (ih ℓ (fun i w g r => (z _ w g r).le)).step v o.alt
      (by rw [iterate_first]; exact Distance.active w)
      (by rw [iterate_first]; exact q)

end
end FastLDMI.Global.Sprint
