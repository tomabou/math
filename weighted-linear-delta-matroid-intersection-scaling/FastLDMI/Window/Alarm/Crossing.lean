import FastLDMI.Window.Tourney.Search

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Alarm
open Cruise SpanRun Transit
open Tier.Sectional (remainder remainder_between)
open Canopy (cut Deep mem_cut)
open DTree (Index)
open Patch Foil Total Watch
open MM (Result)
open Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D δ : Decision V K} {order : List V} {κ : ℕ}
  {f g : V → K} {z₁ : Trace (H V)} {r : H V → ℕ} {s : State (H V) K}

variable {a : V → Star.Kind} {l : ℤ} {f₀ g₀ k₀ : V → K}
  {ρ : V → V → Result K} {π : Plate V K}

variable {d₀ : V → ℤ} {e₀ : V × V}

def left (m : V → V) (a : V → Star.Kind) := univ.filter fun i => velocity m a i = -1
def right (m : V → V) (a : V → Star.Kind) := univ.filter fun i => velocity m a i ≤ 0
def grid (x : Store V K) (a : V → Star.Kind) :=
  Tourney.grid x.q (left x.m a) (right x.m a)

theorem mem :
    (i,j) ∈ grid x a ↔ velocity x.m a i = -1 ∧ velocity x.m a j ≤ 0 ∧ 0 ≤ x.q i + x.q j := by
  simp [grid,Tourney.inGrid,left,right]

def time (m : V → V) (a : V → Star.Kind) (q : V → ℤ) (i j : V) :=
  if velocity m a j = -1 then (q i + q j)/2 else q i + q j

def weigh (m : V → V) (a : V → Star.Kind) (q : V → ℤ) (i j : V) :=
  (⟨time m a q i j,
    steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.jump,.jump,
      .read,.read,.read,.read,.read,.read,.read,.read,.jump,.jump,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.add,.jump,.mul,.write,.write]⟩ : Result ℤ)

theorem cheap (m : V → V) (a : V → Star.Kind) (q : V → ℤ) :
    Tourney.Cheap (weigh m a q) := fun _ _ => show 40 ≤ 80 by decide

theorem monotone (m : V → V) (a : V → Star.Kind) (q : V → ℤ)
    (j i k : V) (e : q i ≤ q k) :
    (weigh m a q i j).value ≤ (weigh m a q k j).value := by
  simp only [weigh,time]
  split <;> omega

theorem pos (p : (i,j) ∈ grid x a) : 0 ≤ time x.m a x.q i j := by
  have q := (mem.mp p).2.2
  unfold time;split <;> omega

/-- Only active–active keys use division by two; the common parity of
the live prices makes this division exact. -/
theorem even (r : Flow x.m a t x.q c) (p : (i,j) ∈ grid x a)
    (e : velocity x.m a j = -1) : x.q i + x.q j = 2 * time x.m a x.q i j := by
  have n (k) (t₀ : velocity x.m a k = -1) : a k ≠ .off :=
    (velocity_zero (m:=x.m)).not.mp (by omega)
  have u₁ := r.live (n i (mem.mp p).1)
  have u₂ := r.live (n j e)
  rw [time,if_pos e]
  omega

end Alarm

end
end FastLDMI.Gliding
