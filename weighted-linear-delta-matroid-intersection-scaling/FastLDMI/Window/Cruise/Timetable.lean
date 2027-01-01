import FastLDMI.Window.Cruise.Fusion

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Cruise
open Patch Foil Total Watch
open MM (Result)
open Polar.Bundle Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D δ : Decision V K} {order : List V} {κ : ℕ}
  {f g : V → K} {z₁ : Trace (H V)} {r : H V → ℕ} {s : State (H V) K}variable {a : V → Star.Kind} {l : ℤ} {H' : V → Prop}

/-- The factor two avoids division when comparing integral event times. -/
def delay (m : V → V) (q : V → ℤ) (i : V) := q i - q (m i)

def through (m : V → V) (q : V → ℤ) (f : V → K) (l : ℤ) :=
  fun i => if delay m q i < 2*l then f i else 0

def instant (m : V → V) (q : V → ℤ) (f : V → K) (l : ℤ) :=
  fun i => if delay m q i = 2*l then f i else 0

structure Schedule (m : V → V) (a : V → Star.Kind) (q : V → ℤ) (f : V → K) : Prop where
  shear : Shear m a f
  later : ∀ ⦃i⦄, f i ≠ 0 → q (m i) ≤ q i

theorem descends (u₁ : a i = .full) (v₁ : m i ≠ i) : velocity m a i = -1 := by
  simp [velocity,u₁,v₁]

theorem Flow.ascends (w : Flow m a t q c) (u₁ : a i = .full) : velocity m a (m i) = 1 := by
  simp [velocity,w.same (w.fixed i),u₁,w.fixed]

namespace Schedule
variable (e : Schedule m a q f)
include e

theorem saved (l : ℤ) : Shear m a (through m q f l) :=
  fun _ p => e.shear (by intro h; exact p (by simp [through,h]))

theorem now (l : ℤ) : Shear m a (instant m q f l) :=
  fun _ p => e.shear (by intro h; exact p (by simp [instant,h]))

theorem zero : through m q f 0 = 0 := by
  ext i
  by_cases h : f i = 0
  · simp [through,h]
  have := e.later h
  simp [through,delay,this.not_gt]

theorem canonical (w : Flow m a t q c) (p : f i ≠ 0) :
    q i % 2 = q (m i) % 2 := by
  have g : a i ≠ .off := by rw [(e.shear p).1];decide
  exact (w.live g).trans (w.live (by rw [w.same (w.fixed i)];exact g)).symm

theorem sum (w : Flow m a t q c) (l : ℤ) :
    through m q f (l+1) = instant m q f l + through m q f l := by
  ext i
  by_cases p : f i = 0
  · simp [through,instant,p]
  have := e.canonical w p
  simp only [through,instant,delay,Pi.add_apply]
  split_ifs <;> try omega
  all_goals simp

theorem aligned (w : Flow m a t q c) (l : ℤ) :
    Matches m (prices m a q l) (instant m q f l) := by
  intro i p
  have r : delay m q i = 2*l := by
    by_contra h; exact p (by simp [instant,h])
  obtain ⟨n,v⟩ := e.now _ p
  unfold delay at r
  simp only [prices,w.ascends n,descends n v,mul_one,mul_neg_one]
  omega

end Schedule

end Cruise

end
end FastLDMI.Gliding
