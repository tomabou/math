import FastLDMI.Window.Cruise.Single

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

/-- Velocities during an interval with no change of groups. -/
def velocity (m : V → V) (a : V → Star.Kind) (i : V) : ℤ :=
  match a i with
  | .pin => if m i = i then -1 else 1
  | .off => 0
  | .full => if m i = i then 1 else -1

def prices (m : V → V) (a : V → Star.Kind) (q : V → ℤ) (l : ℤ) :=
  fun i => q i + l * velocity m a i

def cruise (m : V → V) (a : V → Star.Kind) (f : V → K) : Decision V K :=
  ⟨m,a,fun i => if a i = .full then if m i = i then 1 else f i else 0⟩

structure Flow (m : V → V) (a : V → Star.Kind) (t : Finset V) (q : V → ℤ) (c : ℤ) :
    Prop where
  fixed : ∀ i, m (m i) = m i
  same : ∀ ⦃i j⦄, m i = m j → a i = a j
  special : ∀ ⦃i⦄, i ∈ t → a i = .pin ∧ m i = i
  live : ∀ ⦃i⦄, a i ≠ .off → q i % 2 = c % 2

theorem velocity_cases (m : V → V) (a : V → Star.Kind) (i : V) :
    velocity m a i = -1 ∨ velocity m a i = 0 ∨ velocity m a i = 1 := by
  cases h : a i <;> simp [velocity,h] <;> tauto

theorem velocity_zero : velocity m a i = 0 ↔ a i = .off := by
  cases h : a i <;> simp [velocity,h] <;> split <;> simp

theorem velocity_step (m : V → V) (a : V → Star.Kind) (f : V → K) (i : V) :
    (cruise m a f).step m i = velocity m a i := by
  cases h : a i <;> simp [Decision.step,cruise,velocity,h]

theorem down_iff : (cruise m a f).down m i ↔ velocity m a i = -1 := by
  rw [← Decision.step_neg,velocity_step]

theorem next_price (m : V → V) (a : V → Star.Kind) (f : V → K) (q : V → ℤ) (l : ℤ) :
    (cruise m a f).next m q l = prices m a q l := by
  ext; rw [Decision.next,velocity_step];rfl

namespace Flow
variable (w : Flow m a t q c)
include w

theorem shape (f : V → K) : Motion.Shape m t (cruise m a f) := by
  refine ⟨w.fixed,w.fixed,w.same,fun _ _ h _ => h,w.special,?_,?_⟩
  · intro i y
    change a i = _ at y
    simp [cruise,w.fixed,w.same (w.fixed i),y]
  intro i y
  change a i ≠ _ at y
  simp [cruise,y]

theorem after (l : ℤ) : Flow m a t (prices m a q l) (c-l) := by
  refine ⟨w.fixed,w.same,w.special,?_⟩
  intro i y
  have p := w.live y
  have z := (velocity_zero (m:=m)).not.mpr y
  unfold prices
  rcases velocity_cases m a i with h|h|h <;> rw [h] <;> simp <;> omega

end Flow

end Cruise

end
end FastLDMI.Gliding
