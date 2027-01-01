import FastLDMI.Window.Tiles.Base

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Tiles
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry

open Recode Cells
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {v : Axis V} {k n N κ d r : ℕ} {e : Fin k → V} {g : V → Fin k}
  {b : Axis (Fin k)} {a : V ≃ Fin n} {C D : Finset V} {i j : V}
  {P : Arbor.Input V K} {x y z : Store V K}
  {B L : Matrix V V K} {A : Matrix (Fin k) (Fin k) K}
  {c : Session.Capsule (Fin k) K}

abbrev Buffer (k : ℕ) (K : Type) := ℕ → Option (Matrix (Fin k) (Fin k) K)

def fill (b : Axis (Fin k)) (e : Fin k → V) (a : V ≃ Fin n) (B : Matrix V V K)
    (c : Session.Capsule (Fin k) K) : ℕ → Result (Buffer k K)
  | 0 => ⟨fun _ => none,steps [.read,.jump,.write]⟩
  | d+1 =>
    let p := fill b e a B c d
    let q := castBlock b e a B c d
    ⟨Function.update p.value d (some q.value),p.cost+q.cost+steps [
      .read,.jump,.read,.add,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.write,.write,.write,.write,.write,.write]⟩

theorem fill_spec (u : Flight.Action A κ c)
    (b : Axis (Fin k)) (e : Fin k → V) (a : V ≃ Fin n) (B : Matrix V V K) (d : ℕ) :
    (∀ r < d, (fill b e a B c d).value r = some (block e a B r * A⁻¹)) ∧
    (fill b e a B c d).cost ≤ 3 + d*(41*(k+1)^2+κ+30) := by
  induction d with
  | zero => exact ⟨by simp,by rw [zero_mul];exact le_rfl⟩
  | succ d ih =>
    obtain ⟨h,t⟩ := castBlock_spec u b e a B d
    rw [fill]
    constructor
    · intro r hr
      dsimp only
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with h₀|rfl
      · rw [Function.update_of_ne h₀.ne,ih.1 _ h₀]
      rw [Function.update_self,h]
    · change (fill b e a B c d).cost + (castBlock b e a B c d).cost + 20 ≤ _
      rw [Nat.succ_mul]
      omega

def read (a : V ≃ Fin n) (h : 0 < k) (M : Buffer k K) (i : V) (j : Fin k) : K :=
  match M ((a i).val / k) with
  | none => 0
  | some X => X ⟨(a i).val % k,Nat.mod_lt _ h⟩ j

theorem block_here (h : 0 < k) (e : Fin k → V) (a : V ≃ Fin n) (B : Matrix V V K)
    (i : V) (j : Fin k) : block e a B ((a i).val / k)
        ⟨(a i).val % k,Nat.mod_lt _ h⟩ j = B i (e j) := by
  simp [block,Nat.div_add_mod]

theorem read_ok (u : Flight.Action A κ c)
    (b : Axis (Fin k)) (e : Fin k → V) (a : V ≃ Fin n) (B : Matrix V V K)
    (h : 0 < k) (i : V) (j : Fin k) :
    read a h (fill b e a B c (n/k+1)).value i j = ∑ t, B i (e t) * A⁻¹ t j := by
  have p := Nat.lt_succ_of_le (Nat.div_le_div_right (c:=k) (a i).isLt.le)
  rw [read,(fill_spec u b e a B _).1 _ p]
  simp only [Matrix.mul_apply,block_here h]

end Tiles

end
end FastLDMI.Gliding
