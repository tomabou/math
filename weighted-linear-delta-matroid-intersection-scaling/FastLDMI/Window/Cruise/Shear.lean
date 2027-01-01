import FastLDMI.Window.Cruise.Flow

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

/-- A moving shear has zero hub entry, except for the unit implicitly
stored at a full hub by `cruise`. -/
def Shear (m : V → V) (a : V → Star.Kind) (f : V → K) :=
  ∀ ⦃i⦄, f i ≠ 0 → a i = .full ∧ m i ≠ i

def Matches (m : V → V) (q : V → ℤ) (f : V → K) :=
  ∀ ⦃i⦄, f i ≠ 0 → q (m i) = q i

def hit (m : V → V) (a : V → Star.Kind) (q : V → ℤ) (i j : V) :=
  velocity m a i ≤ 0 ∧ velocity m a j = -1 ∧ q i + q j = 0

def Safe (m : V → V) (a : V → Star.Kind) (q : V → ℤ) (B : Matrix V V K) :=
  ∀ ⦃i j⦄, m i ≠ m j → hit m a q i j → B i j = 0

namespace Shear
variable (σ : Shear m a f)
include σ

theorem rate : (cruise m a f).rate = f := by
  ext i
  by_cases v : f i = 0
  · by_cases w : m i = i <;> simp [Decision.rate,cruise,w,v]
  obtain ⟨h,y⟩ := σ v
  simp [Decision.rate,cruise,h,y]

theorem graded (w : Flow m a t q c) (z : Matches m q f) :
    Grading q c (cruise m a f) := by
  refine ⟨w.live,?_⟩
  intro i n
  by_cases y : m i = i
  · exact congrArg q y
  apply z
  rw [← σ.rate,Decision.rate,if_neg (show (cruise m a f).group i ≠ i from y)]
  exact n

theorem clear (w : Flow m a t q c) (z : Matches m q f)
    (e : Respects (-q) q B) (r : Safe m a q ((cruise m a f).transformed B)) :
    Motion.Clear m (cruise m a f) (tight q B) := by
  intro i j y v p
  rw [← Decision.form,← (σ.graded w z).leading e,tight_apply]
  split
  · apply r y
    refine ⟨?_,down_iff.mp p,by omega⟩
    rcases v with h|h
    · rw [down_iff.mp h];decide
    exact le_of_eq (velocity_zero.mpr h)
  rfl

end Shear

end Cruise

end
end FastLDMI.Gliding
