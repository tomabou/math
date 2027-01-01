import FastLDMI.Window.Cells.Table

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

def heads (v : Axis V) (C : Finset V) (m : V → V) :=
  mark v fun i =>
    ⟨decide (i ∈ C ∧ m i = i),
      steps [.read,.read,.read,.read,.read,.read,.read,.jump,.jump,.write]⟩

def child (v : Axis V) (C : Finset V) (m : V → V) (h : V) :=
  mark v fun i =>
    ⟨decide (i ∈ C ∧ m i = h),
      steps [.read,.read,.read,.read,.read,.read,.read,.jump,.jump,.write]⟩

theorem heads_val (v : Axis V) (C : Finset V) (m : V → V) :
    (heads v C m).value = hubs C m := by
  ext; simp [heads,mark_mem,hubs]

theorem child_val (v : Axis V) (C : Finset V) (m : V → V) (h : V) :
    (child v C m h).value = area C m h := by
  ext; simp [child,mark_mem,area]

theorem heads_cost (v : Axis V) (C : Finset V) (m : V → V) :
    (heads v C m).cost ≤ 4+15*v.len :=
  mark_le (n:=10) v (fun _ => le_rfl)

theorem child_cost (v : Axis V) (C : Finset V) (m : V → V) (h : V) :
    (child v C m h).cost ≤ 4+15*v.len :=
  mark_le (n:=10) v (fun _ => le_rfl)

def complement (C : Finset V) (m : V → V) (h : V) :
    List V → Result (List V)
  | [] => ⟨[],steps [.read,.jump,.write]⟩
  | i::l =>
    let xs := complement C m h l
    ⟨if i ∈ C ∧ m i ≠ h then i :: xs.value else xs.value,
      xs.cost+steps [
      .read,.read,.read,.jump,.read,.read,.read,.read,.jump,.read,
      .read,.read,.read,.jump,.read,.read,.read,.read,.write,.write]⟩

theorem complement_list (C : Finset V) (m : V → V) (h : V) (l : List V) :
    (complement C m h l).value = l.filter (fun i => decide (i ∈ C ∧ m i ≠ h)) ∧
    (complement C m h l).cost = 3 + 20*l.length := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    rw [complement,List.filter_cons,List.length_cons]
    refine ⟨by simp only [ih.1,decide_eq_true_eq],?_⟩
    change (complement C m h l).cost+20 = _
    omega

theorem complement_size (v : Axis V) (C : Finset V) (m : V → V) (h : V) :
    (complement C m h v.indices).value.length = (other C m h).card := by
  rw [(complement_list ..).1,←List.toFinset_card_of_nodup (v.nodup.filter _)]
  congr 1
  ext
  simp [v.contains,other]

end Cells

end
end FastLDMI.Gliding
