import Rank2.Merge.Crop

/-! Prepare the right child of a merge. The old point on its coordinates
has not been changed by the first child. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Merge
open Matrix Transfer Run

variable {K : Type} [Field K] {d c r s u w h b : ℕ} {g : Gauge K}
variable {n t k v m l : ℕ} {ε : ℝ}
open Internal Polynomial Code
variable {P : ℕ[X]} {a : Chart s c u r K} {z : Fin d → K} {x y : Fin s → K}
open Elim
variable [DecidableEq K] {M N G B W : ℕ}
variable {p : Kit (n+k) c u r} {a' : Chart (n+k) c u r K} {y' : Fin n → K}

def startRight (a : Chart (n+k) c u r K) (y : Fin n → K) :=
  recenter a (splice a.1.1 y)

def rightChart (a : Chart (n+k) c u r K) (y : Fin n → K) :=
  slice (Fin.natAdd n) (startRight a y)

def rightCode (p : Kit (n+k) c u r) :
    Code (Both (Chart (n+k) c u r) (Point n)) (Chart k c u r) :=
  ((.pair .fst (paste .snd (.seq .fst (.seq .fst .fst)) (Fin.natAdd n)) :
    Code (Both (Chart (n+k) c u r) (Point n)) _).seq (rebase p)).seq
      (crop c u r (Fin.natAdd n))

def Moves (p : Kit s c u r) (w M : ℕ) (P : ℕ[X]) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ)
    (a : Chart s c u r K) (y : Fin s → K),
    Low g h (Chart s c u r) a → Stage.Bounded g h y → Legal a.1 y →
      Cost g (rebase p) (a,y) (recenter a y) w (P.eval (h+M))

omit [DecidableEq K] in
theorem splice_low (ha : Low g h (Chart (n+k) c u r) a') (hz : Stage.Alphabet g b z)
    (hy : ∀ i, y' i ∈ Set.range z) :
    Stage.Bounded g (b+h) (splice a'.1.1 y') := by
  intro i
  induction i using Fin.addCases with
  | left i =>
    obtain ⟨j,hj⟩ := hy i
    rw [splice,Fin.append_left,← hj]
    exact (hz.2 j).trans (by omega)
  | right i =>
    rw [splice,Fin.append_right,Function.comp_apply]
    exact (show height g (a'.1.1 (Fin.natAdd n i)) ≤ h from ha.1.1 _).trans (by omega)

theorem right_ok (hn : 0 < N) (hnm : N ≤ M) (hs : n+k ≤ N)
    (hk : Fintype.card (Block k c) ≤ N) (hj : Fintype.card (Slot u r) ≤ M)
    (hp : Moves p w M P) (hz : Stage.Alphabet g b z) (ha : Ready g h z a')
    (hy : ∀ i, y' i ∈ Set.range z)
    (hl : Holds (slice (Fin.castAdd k) a') y') :
    Meets ((rightCode p).run (height g) (a',y')) (rightChart a' y')
      (47*(M*N)+w) (h+P.eval (b+h+M)) ∧ Ready g h z (rightChart a' y') := by
  have he := first a'.1.1 y'
  have hr := he.holds (Fin.castAdd_injective _ _) hl
  have hh := ha.recenter (he.on fun i => Or.inr (hy i)) hr
  have hb := hh.slice (Fin.natAdd_injective k n)
  let D := Both (Chart (n+k) c u r) (Point n)
  have h₀ : Meets ((Code.fst : Code D (Chart (n+k) c u r)).run (height g) (a',y'))
      a' 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₁ : Meets ((Code.snd : Code D (Point n)).run (height g) (a',y'))
      y' 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets ((.seq .fst (.seq .fst .fst) : Code D (Point (n+k))).run
      (height g) (a',y')) a'.1.1 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hx := paste_ok h₁ h₂ (Fin.natAdd n)
  have hc := hp K g (b+h) _ _ (ha.low.mono (by omega)) (splice_low ha.low hz hy) hr.1
  have hq := crop_ok hh.low hn hnm (by omega : k ≤ N) hk hj (Fin.natAdd n)
  have hw := seq_meets (seq_meets (pair_meets h₀ hx) hc.run) hq.run
  have hn' := hnm.trans (Nat.le_mul_of_pos_right _ hn)
  exact ⟨hw.weaken (by omega) (by omega),hb⟩

omit [DecidableEq K] in
theorem combine (hl : Holds (slice (Fin.castAdd k) a') y')
    {v : Fin k → K} (hr : Holds (rightChart a' y') v) :
    Holds a' (Fin.append y' v) := by
  have h₀ := (first a'.1.1 y').holds (Fin.castAdd_injective _ _) hl
  have h₁ : Insert (Fin.natAdd n) (startRight a' y').1.1 v (Fin.append y' v) :=
    second a'.1.1 y' v
  exact Holds.trans h₀.1 (h₁.holds (Fin.natAdd_injective _ _) hr)

end Rank2.Merge
