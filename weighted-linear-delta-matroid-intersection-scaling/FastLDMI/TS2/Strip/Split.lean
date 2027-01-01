import FastLDMI.TS2.Strip.Prepare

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

/-- A charged traversal of the requested prefix. Stop cases pay for
both tag tests and construction of the output pair. The recursive
case additionally reads the head, tail and counter, and decrements. -/
def split {X : Type} : ℕ → List X → Pulse (List X × List X)
  | 0, L => do
    let _ ← ref L
    Pulse.join [] L
  | _+1, [] => do
    let _ ← ref true
    let _ ← ref true
    Pulse.join [] []
  | m+1, x::L => do
    let _ ← ref false
    let _ ← ref false
    let a ← ref x
    let _ ← ref L
    let u ← Pulse.minus (m+1) 1
    let p ← split u L
    let h ← Pulse.fst p
    let r ← Pulse.snd p
    let y ← cons a h
    Pulse.join y r

theorem split_val {X : Type} (T : ℕ) (L : List X) :
    (split T L).val = (L.take T,L.drop T) := by
  induction T generalizing L with
  | zero => rw [split]; rfl
  | succ m ih =>
    cases L with
    | nil => rfl
    | cons x L =>
      change (x::(split m L).val.1,(split m L).val.2) = _
      rw [ih]
      rfl

theorem split_time {X : Type} (T : ℕ) (L : List X) :
    (split T L).time ≤ 10+38*T := by
  induction T generalizing L with
  | zero =>
    rw [split]
    change 6 ≤ 10+38*0
    decide
  | succ m ih =>
    cases L with
    | nil => change 8 ≤ _;omega
    | cons x L =>
      specialize ih L
      rw [split]
      simp only [bind_time,ref_val,ref_time,Pulse.minus,Nat.add_sub_cancel,Pulse.fst,Pulse.snd,Pulse.cons,Pulse.join]
      omega

end Strip

end
end FastLDMI.TS2
