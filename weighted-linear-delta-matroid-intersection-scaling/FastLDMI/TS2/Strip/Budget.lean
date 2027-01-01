import FastLDMI.TS2.Strip.Result

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Strip

open Pulse (ref read put tab cons roll fmul fadd fsub fneg bind_val bind_time ref_val ref_time
  roll_val roll_le tab_val tab_le test test_val test_time)
open Star (unitVec)
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t D E W : Finset V}
    {f g : V → K} {i j : V} {a b c d : K} {n k : ℕ}
variable {U : I → Finset V} {A : Bank I V K} {F : Lookup I V K}
    {L M : Work I V K} {X : Item I V K}

open Pulse (fill fill_time fill_val cell cell_val cell_time invoke invoke_val invoke_time)
variable {π : K × K → Pulse K} {u : Axis V}
    {α : V ≃ Fin n} {δ : I ≃ Fin k} {β : MM.Bank}
variable [Fintype I] [DecidableEq I]
variable {d : Axis I} {T m : ℕ}

def budget (β : MM.Bank) (K : Type) [Field K] (k n T : ℕ) :=
  cap β K k n + (k+1)*600*T*T

theorem common {a j r : ℕ} (p : 0 < a) (b : j ≤ T) (c : r+1 ≤ T*a) (k : ℕ) :
    50+38*T+(5+k*5+(k+1)*(60*(r+1)+j*(255+120*a))) ≤ (k+1)*(600*(T*a)) := by
  have i := Nat.le_mul_of_pos_right T p
  have q := Nat.mul_le_mul_right a b
  have u : 60*(r+1)+j*(255+120*a) ≤ 435*(T*a) := by
    rw [Nat.mul_add j, Nat.mul_left_comm j 120]
    omega
  have l := Nat.mul_le_mul_left (k+1) u
  have d := Nat.mul_le_mul_left k (show 1 ≤ T*a by omega)
  nlinarith

theorem debit {a v : ℕ} (g : v ≤ (k+1)*(600*(T*a))) :
    T*v ≤ budget β K k n T*a := by
  refine (Nat.mul_le_mul_left T g).trans ?_
  unfold budget
  nlinarith [Nat.zero_le (cap β K k n*a)]

theorem debitMore {a v : ℕ} (g : v ≤ cap β K k n+(k+1)*(600*(T*a))) (e : T ≤ a) :
    T*v ≤ budget β K k n T*a := by
  refine (Nat.mul_le_mul_left T g).trans ?_
  unfold budget
  nlinarith [Nat.mul_le_mul_left (cap β K k n) e]

end Strip

end
end FastLDMI.TS2
