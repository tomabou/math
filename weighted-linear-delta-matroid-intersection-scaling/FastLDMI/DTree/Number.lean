import FastLDMI.DTree.Rename

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Materializing a finite loop domain -/

open Arms.Dag Blocking MM
namespace Index
variable {A : Type} {n m k : ℕ} {l : List V} {p : V → MM.Result A}

open Blocking.Emit
omit [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]


def ranging : (n : ℕ) → Result (List (Fin n))
  | 0 => ⟨[],steps [.read,.jump,.write]⟩
  | n+1 =>
    let x := ranging n
    let y := Seq.maps (fun i => ⟨Fin.succ i,steps [.read,.add,.write]⟩) x.value
    ⟨0::y.value,x.cost+y.cost+steps [.read,.jump,.read,.jump,.read,.read,
      .jump,.read,.read,.write]⟩

theorem ranging_spec (n : ℕ) :
    (ranging n).value = List.finRange n ∧ (ranging n).cost ≤ 13*(n+1)^2 := by
  induction n with
  | zero => exact ⟨rfl,by simp [ranging,steps]⟩
  | succ n ih =>
    have k := Seq.maps_le (T:=3) (fun i => ⟨Fin.succ i,3⟩)
      (ranging n).value _ (fun _ => rfl) (fun _ => le_rfl)
    let y := Seq.maps (fun i => ⟨Fin.succ i,3⟩) (ranging n).value
    change 0 :: y.value = _ ∧ (ranging n).cost+y.cost+10 ≤ _
    constructor
    · rw [List.finRange_succ,show y.value = _ from k.1,ih.1]
    have a := k.2
    rw [show (ranging n).value.length = n by rw [ih.1,List.length_finRange]] at a
    change y.cost ≤ _ at a
    nlinarith [ih.2]

def numbers (n : ℕ) : Result (Index (Fin n)) :=
  let x := ranging n
  have e := (ranging_spec n).1
  ⟨⟨x.value,by rw [e];exact List.nodup_finRange _,
     by rw [e];exact List.mem_finRange⟩,x.cost+steps [.read,.jump,.write]⟩

theorem numbers_cost (n : ℕ) : (numbers n).cost ≤ 16*(n+1)^2 := by
  change (ranging n).cost+3 ≤ _
  have h := (ranging_spec n).2
  nlinarith [Nat.zero_le n]

end Index

end
end FastLDMI.DTree
