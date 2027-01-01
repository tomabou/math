import FastLDMI.Window.Cells.Mask

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Cells
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry
open Recode
variable {V U K : Type} [Fintype V] [DecidableEq V] [Field K] {v : Axis V}
  {C D H : Finset V} {m : V → V} {h i j : V}
  {P : Arbor.Input V K} {x y : Store V K} {a : V → Twig V K}
  {L M A B R J : Matrix V V K} {b : Bed V K} {t : Twig V K}
  {k n N : ℕ} {f : V → K} {l : ℤ} {q : V → ℤ}

/-!
An internal row has entries only for indices in a different child.
The row backing array has arbitrary contents off this domain. Read
access there is guarded and returns a scalar zero. In particular,
creating a backing array here never initializes its unused entries.
The additional reads in a copy include indirect addressing through
the two index maps and the bounded test for a zero cell.
-/

def copy (A : Matrix V V K) (i : V) (init : V → K) : List V → Result (V → K)
  | [] => ⟨init,steps [.read,.jump,.read,.write]⟩
  | j::l =>
    let u := copy A i init l
    ⟨Function.update u.value j (A i j),
      u.cost+steps [
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
      .read,.jump,.read,.read,.read,.jump,.read,.read,.read,.jump,
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
      .write,.write]⟩

theorem copy_on (A : Matrix V V K) (i j : V) (init : V → K) (l : List V)
    (u : j ∈ l) : (copy A i init l).value j = A i j := by
  induction l with
  | nil => contradiction
  | cons k l ih =>
    rw [copy]
    by_cases h : j = k
    · rw [h];simp
    exact (Function.update_of_ne h _ _).trans (ih ((List.mem_cons.mp u).resolve_left h))

theorem copy_time (A : Matrix V V K) (i : V) (init : V → K) (l : List V) :
    (copy A i init l).cost = 4+32*l.length := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [copy,List.length_cons]
    change (copy A i init l).cost+32 = _
    omega

def guard (C : Finset V) (m : V → V) (i : V) (r : V → K) (j : V) :=
  if i ∈ C ∧ j ∈ C ∧ m j ≠ m i then r j else 0

def cell (C : Finset V) (m : V → V) (i : V) (r : V → K) (j : V) : Result K :=
  ⟨guard C m i r j,steps [
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
      .read,.jump,.read,.read,.read,.jump,.read,.read,.read,.jump,
      .read,.read,.read,.write]⟩

theorem cell_at (C : Finset V) (m : V → V) (i : V) (r : V → K) (j : V) :
    (cell C m i r j).value = guard C m i r j ∧ (cell C m i r j).cost = 24 := ⟨rfl,rfl⟩

def lists (v : Axis V) (C : Finset V) (m : V → V) :=
  tab v (ifHere (hubs C m) (fun h => complement C m h v.indices) [])

theorem lists_time (v : Axis V) (C : Finset V) (m : V → V) :
    (lists v C m).cost = 4+10*v.len+(hubs C m).card*(3+20*v.len) := by
  unfold lists; rw [tab_if]
  simp only [(complement_list ..).2,sum_const,nsmul_eq_mul,Nat.cast_id];rfl

theorem lists_at (v : Axis V) (C : Finset V) (m : V → V) (h : V) (u : h ∈ hubs C m) :
    (lists v C m).value h = (complement C m h v.indices).value :=
  ifHere_eq _ _ _ _ u

end Cells

end
end FastLDMI.Gliding
