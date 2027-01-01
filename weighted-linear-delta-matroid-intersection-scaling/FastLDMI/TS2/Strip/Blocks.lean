import FastLDMI.TS2.Strip.Split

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

def nilbank (d : Axis I) (V K : Type) := tab d fun _ => ref ([] : Rope V K)
def zeroes (I V K : Type) [Field K] : Lookup I V K := fun _ _ => Pulse.join 0 0

theorem nil_solved (B : Matrix V V K) (U : I → Finset V) (d : Axis I) :
    Solved B U ∅ (nilbank d V K).val := by
  intro q
  rw [inter_empty]
  exact vacant B

theorem nil_table (B : Matrix V V K) (d : Axis I) :
    Table B (nilbank d V K).val (zeroes I V K) := by
  refine ⟨?_,fun _ _ => by change 4 ≤ 10;decide⟩
  intro q i
  change (0,0) = (B i ⬝ᵥ (0:V → K),B i ⬝ᵥ (0:V → K))
  simp

def ending (d : Axis I) (B : Matrix V V K) (L : Work I V K) := do
  let A ← nilbank d V K
  batch d B (zeroes I V K) A L

def stage (β : MM.Bank) (d : Axis I) (u : Axis V) (α : V ≃ Fin n) (δ : I ≃ Fin k)
    (B : Matrix V V K) (L : Work I V K) (A : Bank I V K) := do
  let R ← prepare β d u α δ B A
  batch d B (lookup R) A L

def blocks (β : MM.Bank) (d : Axis I) (u : Axis V) (α : V ≃ Fin n) (δ : I ≃ Fin k)
    (T : ℕ) (B : Matrix V V K) : ℕ → Work I V K → Pulse (Bank I V K)
  | 0, _ => do
    let _ ← ref true
    nilbank d V K
  | m+1, L => do
    let _ ← ref false
    let p ← split T L
    let H ← Pulse.fst p
    let R ← Pulse.snd p
    let v ← ref R.isEmpty
    test v (fun _ => ending d B H) fun _ => do
      let _ ← ref m
      let A ← blocks β d u α δ T B m R
      stage β d u α δ B H A

theorem chunk (z : Chain h B U s L ∅) (T : ℕ) :
    ∃ t, Chain h B U s (L.take T) t ∧ Chain h B U t (L.drop T) ∅ :=
  Chain.split (by rw [List.take_append_drop];exact z)

end Strip

end
end FastLDMI.TS2
