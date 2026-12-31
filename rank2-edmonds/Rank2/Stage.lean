import Rank2.GridTheorem
import Rank2.Generic

/-! Contracts between stages of the rank search. The second size term
in the main theorem only pays for stages on the compressed instance.
The rank gap in this specification is a mathematical postcondition.
It is never available as a run-time test. -/
set_option autoImplicit false
noncomputable section
namespace Rank2
open Run Pencil Polynomial

abbrev SearchInput (d n p m : ℕ) : Wire :=
  Both (Point d) (Both (Data n p m) (Both (Mask m) (Point m)))
abbrev Stage (d n p m : ℕ) := Code (SearchInput d n p m) (Point m)

namespace Stage
variable {d n p m w i j : ℕ} {K : Type} [Field K]
def Bounded (g : Gauge K) (b : ℕ) (t : Fin m → K) := ∀ k, height g (t k) ≤ b

def Alphabet (g : Gauge K) (b : ℕ) (z : Fin d → K) : Prop :=
  Function.Injective z ∧ Bounded g b z

def Close (a : Data n p m K) (s : Support m) (t : Fin m → K) (i : ℕ) : Prop :=
  rank a s ≤ numeric a s t + i

def Achieves (q : Stage d n p m) (i j w : ℕ) (H : ℕ[X]) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b h : ℕ) (z : Fin d → K)
    (a : Data n p m K) (s : Support m) (t : Fin m → K),
    Alphabet g b z → InputBound g b a → Bounded g h t → Close a s t i →
    ∃ t' : Fin m → K,
      Meets (q.run (height g) (z,a,s,t)) t' w (H.eval (b+d+m+h)) ∧
      Bounded g (h + H.eval (b+d+m)) t' ∧ Close a s t' j

def Size (d n p m c : ℕ) :=
  n ≤ 4 * width m ∧ p ≤ 4 * width m ∧ c * width m ^ 2 ≤ d

/-- The time constant may depend on the exponent slack and on the
incoming gap constant. -/
def Speed (input output : ℕ → ℕ) (e : ℝ) : Prop :=
  ∃ (c : ℕ) (D : ℝ) (H : ℕ[X]), 0 < D ∧
    ∀ d n p m : ℕ, Size d n p m c → ∃ (q : Stage d n p m) (w : ℕ),
      Achieves q (input m) (output m) w H ∧ (w:ℝ) ≤ D*(width m:ℝ)^e

def slack (e : ℝ) (B m : ℕ) := B * ⌈(width m:ℝ)^e⌉₊

def Batch (ε : ℝ) := ∃ B, Speed (fun m => 2*m) (slack (199/200) B) (599/200+ε)
def Local (ε : ℝ) := ∀ B, ∃ C, Speed (slack (199/200) B) (slack (18/25) C) (599/200+ε)
def Middle (ε : ℝ) := ∀ C, Speed (slack (18/25) C) (fun _ => 0) (599/200+ε)
def Warm (ε : ℝ) := Speed (fun _ => 2) (fun _ => 0) (5/2+ε)

end Stage
end Rank2
