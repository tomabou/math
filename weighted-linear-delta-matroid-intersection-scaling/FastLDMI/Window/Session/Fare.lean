import FastLDMI.Window.Queue.Execute

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open MM Arms.Dag
noncomputable section
namespace Session
open Queue
open Batched (Line)
variable {K V : Type} [Field K] [DecidableEq V] {i j h : V} {r : V → K}
  {l₀ l₁ : List (Line V K)} {v : Axis V} {n k b H N : ℕ} {d : MM.Bank} {ε C : ℝ}
  {Y X A B : Matrix V V K} {c : Bool}
variable {a p : Slot V K} {l m : List (Slot V K)}
variable {t m₀ k₀ : ℕ} {z : List (List (Slot V K))}
variable {x y : Tray V K}

def rate (C ε : ℝ) (N : ℕ) := Queue.cost C ε N + 600

def fare (n b r t k : ℕ) := r*(n+1)*(t*(n+1)+k*b)

theorem fare_add (n b r t u k m : ℕ) :
    fare n b r (t+u) (k+m) = fare n b r t k + fare n b r u m := by
  unfold fare; ring

theorem fare_mono (n b r : ℕ) (e : t ≤ m₀) (f : k ≤ k₀) :
    fare n b r t k ≤ fare n b r m₀ k₀ := by unfold fare; gcongr

theorem fare_zero (n b r : ℕ) : fare n b r 0 0 = 0 := by simp [fare]

theorem refund (n b A t k : ℕ) (h : 0 < b) :
    3+110*(n+1)*(2*b+1)*k + 20 + fare n b (A+600) 0 (k+t) ≤
      fare n b (A+600) 0 t + fare n b (A+600) 0 (2*k+1) := by
  have y := Nat.le_mul_of_pos_left k h
  have z := Nat.mul_le_mul_left n y
  unfold fare
  ring_nf at y z ⊢; omega

theorem commit (n b A t k : ℕ) (h : 0 < b) :
    3+110*(n+1)*(2*b+1)*k + A*(n+1)*((k+t)*b+(n+1)) + 20*(n+1) + 32 +
      fare n b (A+600) 0 0 ≤
    fare n b (A+600) 0 t + fare n b (A+600) 1 (2*k+1) := by
  have y := Nat.le_mul_of_pos_left k h
  have z := Nat.mul_le_mul_left n y
  unfold fare
  ring_nf at y z ⊢; omega

theorem last (n b A k : ℕ) :
    A*(n+1)*(k*b+(n+1)) + 20 ≤ fare n b (A+600) 1 k := by
  unfold fare; ring_nf; omega

theorem open_bound (n b A : ℕ) : 20*(n+1)+8 ≤ fare n b (A+600) 1 0 := by
  unfold fare; ring_nf; omega

end Session

end
end FastLDMI.Gliding
