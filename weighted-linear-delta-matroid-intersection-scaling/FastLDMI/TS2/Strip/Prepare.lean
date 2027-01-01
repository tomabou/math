import FastLDMI.TS2.Strip.Product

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

def gather (d : Axis I) (u : Axis V) (α : V ≃ Fin n) (δ : I ≃ Fin k)
    (X Y : Matrix (Fin k) (Fin n) K) :=
  fill d u fun q i => do
    let b ← read δ q
    let a ← read α i
    let x ← cell X b a
    let y ← cell Y b a
    Pulse.join x y

theorem gather_time (d : Axis I) (u : Axis V) (α : V ≃ Fin n) (δ : I ≃ Fin k)
    (X Y : Matrix (Fin k) (Fin n) K) :
    (gather d u α δ X Y).time ≤ 6+k*(8+n*32) := by
  unfold gather
  refine (fill_time d u (n:=28) (fun _ _ => le_rfl)).trans ?_
  rw [axis d δ,axis u α]

def prepare (β : MM.Bank) (d : Axis I) (u : Axis V) (α : V ≃ Fin n) (δ : I ≃ Fin k)
    (B : Matrix V V K) (A : Bank I V K) := do
  let X ← multiply β u α δ B Pulse.fst A
  let Y ← multiply β u α δ B Pulse.snd A
  gather d u α δ (Matrix.of X) (Matrix.of Y)

def cap (β : MM.Bank) (K : Type) [Field K] (k n : ℕ) :=
  8+2*fee β K k n+k*(8+n*32)

def lookup (T : Matrix I V (K × K)) : Lookup I V K := cell T

theorem prepare_time (g : β.Good) (d : Axis I) (u : Axis V) (α : V ≃ Fin n) (δ : I ≃ Fin k)
    (z : Solved B U s A) : (prepare β d u α δ B A).time ≤ cap β K k n := by
  let X := (multiply β u α δ B Pulse.fst A).val
  let Y := (multiply β u α δ B Pulse.snd A).val
  have a := gather_time d u α δ (Matrix.of X) (Matrix.of Y)
  have b := multiply_time g u (π:=Pulse.fst) (fun _ => by change 2 ≤ 3;decide) z α δ
  have c := multiply_time g u (π:=Pulse.snd) (fun _ => by change 2 ≤ 3;decide) z α δ
  simp only [prepare,bind_time,cap]
  unfold X Y at a
  omega

theorem prepares (g : β.Good) (d : Axis I) (u : Axis V) (α : V ≃ Fin n) (δ : I ≃ Fin k)
    (B : Matrix V V K) (A : Bank I V K) :
    Table B A (lookup (prepare β d u α δ B A).val) := by
  refine ⟨?_,fun _ _ => by change 7 ≤ 10;decide⟩
  intro q i
  simp only [Cache.Reads,lookup,cell_val,prepare,bind_val,gather,fill_val,of_apply,
    Pulse.read,Pulse.join,multiply_val g,left_row,right_row]

end Strip

end
end FastLDMI.TS2
