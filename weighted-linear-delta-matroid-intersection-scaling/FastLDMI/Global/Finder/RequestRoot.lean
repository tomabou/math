import FastLDMI.Global.Finder.RequestTied
import FastLDMI.Global.Finder.Compressed
import FastLDMI.Global.Spoke.Cell
import FastLDMI.Global.Marked.Request
import FastLDMI.Global.Join.Factors

/-! # The search at the exposed roots of a cache -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Finder.Plate
open Numeric Numeric.Dispatch Polar Arbor Scaling
noncomputable section

set_option synthInstance.maxSize 1800
variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] {m i N u c h fee γ : ℕ} {ε : ℝ}

abbrev Process (T I K : Type) :=
  Task (Store (Axes T I) K × Square T I K × (Axes T I → Spoke.Cell (Axes T I) K) ×
    Finset T × ℕ × ℕ) (Option (Finset T × Finset I × ℕ))

structure Verified (s : Process T I K) (data : Data T I) (N γ fee : ℕ) : Prop where
  deterministic : s.Deterministic
  one : ∀ {F : Chart T I K} {X L} {Y : Badge.Info (Axes T I) K} {z},
    Marked.Prepared data.M (largeLimit N) F X L →
    (∀ e, F.tight ∅ e → e = ∅) →
    Badge.Ready (plant F) All X.toBed L Y →
    Spoke.Range γ ((largeLimit N+1)*data.M) univ X.m Y z →
    ∀ q : Cap, q.goal ≤ data.M^2 →
    let B := Tape.table Y.physical (plant F).mat
    let input := (X,B,z,F.live,q.goal,Chart.capBound data q)
    (Task.Under s input none (fee*(data.M*q.root)) ∧ F.stopped) ∨
      ∃ t d g, Task.Under s input (some (t,d,g)) (fee*(data.M*q.root+t.card+d.card)) ∧
        F.tight t d ∧ F.saturated t d ∧ t.card = 2*g ∧ 0 < g ∧ g ≤ q.goal ∧
        (g < q.goal → F.exhaustedAt t d (Chart.capBound data q))

def cutoff (N : ℕ) := 4 * root N * root (root N)
def slack (N : ℕ) := root (root (root (root N)))

def Available (K : Type) [Field K] [DecidableEq K] (m i : ℕ) (data : Label m i)
    (N γ c : ℕ) :=
  ∃ s : Process (Term m i) (Fin i) K, ∃ fee, fee ≤ c*N*data.M ∧ Verified s data N γ fee

/-- A uniform coefficient for large instances, affine in the recursive coefficient,
and a separate finite-size fallback which calls no smaller instances. -/
def Supplies (ε : ℝ) (γ h : ℕ → ℕ) : Prop :=
  (∃ f, Series f ε ∧
    ∀ (K : Type) [Field K] [DecidableEq K] (m i N u : ℕ) (data : Label m i),
      Geometry m i N u data → ∀ c, Tied.history K N (cutoff N) (h N) c →
      Available K m i data N (γ N) (f N * (1 + c / slack N))) ∧
  (∀ B : ℕ, ∃ A : ℕ,
    ∀ (K : Type) [Field K] [DecidableEq K] (m i N u : ℕ) (data : Label m i),
      Geometry m i N u data → N ≤ B → Available K m i data N (γ N) A)

end
end FastLDMI.Global.Finder.Plate
