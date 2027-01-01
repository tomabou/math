import FastLDMI.TS2.Strip.Scatter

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
    {α : V ≃ Fin n} {δ : I ≃ Fin k}

def fin (n : ℕ) : Axis (Fin n) := .fin n ⟨0,0,0,0⟩
@[simp] theorem fin_len (n : ℕ) : (fin n).len = n := by simp [Axis.length_eq]

theorem dimension (α : V ≃ Fin n) : Fintype.card V = n :=
  (Fintype.card_congr α).trans (Fintype.card_fin _)

theorem axis (u : Axis V) (α : V ≃ Fin n) : u.len = n :=
  (Axis.length_eq _).trans (dimension α)

def column (u : Axis V) (π : K × K → Pulse K) (v : Fin n → V) (d : Fin k → I)
    (A : Bank I V K) (i : Fin k) := do
  let q ← read d i
  let x ← read A q
  let p ← row u π x
  tab (fin n) fun j => do
    let a ← read v j
    read p a

theorem column_time (u : Axis V) (e : ∀ r, (π r).time ≤ 3) (z : Solved B U s A)
    (α : V ≃ Fin n) (d : Fin k → I) (i : Fin k) :
    (column u π α.symm d A i).time ≤ 21+n*52 := by
  have a := row_time u e (A (d i))
  rw [axis u α] at a
  have b := (z.len (d i)).trans ((card_le_univ _).trans (dimension α).le)
  have l (p : V → K) := tab_le (fin n)
    (p := fun j => do let w ← read α.symm j; read p w) (n:=7) (fun _ => le_rfl)
  specialize l (row u π (A (d i))).val
  rw [fin_len] at l
  simp only [column,bind_time,bind_val,Pulse.read] at l ⊢
  omega

def packed (u : Axis V) (π : K × K → Pulse K) (α : V ≃ Fin n) (δ : I ≃ Fin k)
    (A : Bank I V K) := do
  let a ← ref α.symm
  let d ← ref δ.symm
  let p ← tab (fin k) (column u π a d A)
  ref (Matrix.of p)

theorem packed_val (u : Axis V) (π : K × K → Pulse K) (α : V ≃ Fin n) (δ : I ≃ Fin k)
    (A : Bank I V K) :
    (packed u π α δ A).val =
      (Matrix.of (fun q => (row u π (A q)).val)).submatrix δ.symm α.symm := rfl

theorem packed_time (u : Axis V) (e : ∀ r, (π r).time ≤ 3) (z : Solved B U s A)
    (α : V ≃ Fin n) (δ : I ≃ Fin k) :
    (packed u π α δ A).time ≤ 10+k*(25+n*52) := by
  have a := tab_le (fin k) (column_time u e z α δ.symm)
  rw [fin_len,show 21+n*52+4 = 25+n*52 by omega] at a
  simp only [packed,bind_time,ref_time,ref_val]
  omega

end Strip

end
end FastLDMI.TS2
