import FastLDMI.TS2.Strip.Packed
import FastLDMI.TimeSplit.Rectangle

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

def array (α : V ≃ Fin n) (B : Matrix V V K) := do
  let a ← ref α.symm
  fill (fin n) (fin n) fun i j => do
    let x ← read a j
    let y ← read a i
    cell B x y

theorem array_val (α : V ≃ Fin n) (B : Matrix V V K) :
    (array α B).val = Bᵀ.submatrix α.symm α.symm := rfl

theorem array_time (α : V ≃ Fin n) (B : Matrix V V K) :
    (array α B).time ≤ 8+n*(8+n*19) := by
  unfold array
  rw [bind_time,ref_time,ref_val]
  refine (Nat.add_le_add_left (fill_time _ _ (n:=15) (fun _ _ => le_rfl)) _).trans ?_
  norm_num [fin_len]
  omega

def multiply (β : MM.Bank) (u : Axis V) (α : V ≃ Fin n) (δ : I ≃ Fin k)
    (B : Matrix V V K) (π : K × K → Pulse K) (A : Bank I V K) := do
  let r ← packed u π α δ A
  let b ← array α B
  invoke (TimeSplit.run β r b)

theorem multiply_val (g : β.Good) (u : Axis V) (α : V ≃ Fin n) (δ : I ≃ Fin k)
    (B : Matrix V V K) (π : K × K → Pulse K) (A : Bank I V K) (q : I) (i : V) :
    (multiply β u α δ B π A).val (δ q) (α i) = B i ⬝ᵥ (row u π (A q)).val := by
  simp only [multiply,bind_val,packed_val,array_val,invoke_val,TimeSplit.run_eq g,
    submatrix_mul_equiv,submatrix_apply,Equiv.symm_apply_apply]
  rw [dotProduct_comm]
  rfl

def fee (β : MM.Bank) (K : Type) [Field K] (k n : ℕ) :=
  21+k*(25+n*52)+n*(8+n*19)+TimeSplit.time β K k n n

theorem multiply_time (g : β.Good) (u : Axis V) (e : ∀ r, (π r).time ≤ 3)
    (z : Solved B U s A) (α : V ≃ Fin n) (δ : I ≃ Fin k) :
    (multiply β u α δ B π A).time ≤ fee β K k n := by
  have c := packed_time u e z α δ
  have d := array_time α B
  simp only [fee,multiply,bind_time,invoke_time,TimeSplit.run_eq g]
  omega

end Strip

end
end FastLDMI.TS2
