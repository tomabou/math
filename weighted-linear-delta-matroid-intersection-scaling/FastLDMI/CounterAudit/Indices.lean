import FastLDMI.CounterAudit.Frame

/-! Build a compact axis by decrementing and prepending, paying the setup and each iteration. -/

namespace FastLDMI.CounterAudit
open Arms Arms.DNS
open Arms.Dag (Measured)
open scoped Matrix

noncomputable section
namespace Sizes
variable {V W U T A B K : Type}

open Arms.Coordinates

def reserve {n : ℕ} : (k : ℕ) → k ≤ n → List (Fin n) → Measured (List (Fin n))
  | 0,_,l => ⟨l,3⟩
  | k+1,h,l =>
    let j : Steps.Evaluation ℕ := ⟨(k+1)-1,[.compare,.branch,.arithmetic,.store,.store,.jump]⟩
    let i : Fin n := ⟨j.value,h⟩
    let u := reserve j.value i.isLt.le (i::l)
    ⟨u.result,j.events.length+u.time⟩

theorem reserve_ok {n k : ℕ} (h : k ≤ n) (l : List (Fin n)) :
    reserve k h l = ⟨(List.finRange k).map (Fin.castLE h) ++ l,3+6*k⟩ := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [reserve,List.finRange_succ_last,List.map_append,List.map_map,
      List.append_assoc]
    simp only [Nat.add_sub_cancel,ih]
    apply congrArg₂ Measured.mk
    · rfl
    change 6+(3+6*k) = _
    omega

def indices (n : ℕ) : Measured (List (Fin n)) :=
  let r := reserve n (le_refl n) []
  ⟨r.result,3+r.time⟩

theorem indices_ok (n : ℕ) : indices n = ⟨(localAxis n).indices,scanInit n⟩ := by
  rw [indices,reserve_ok]
  apply congrArg₂ Measured.mk
  · change (List.finRange n).map _ ++ [] = List.finRange n
    simp
  change 3+(3+6*n) = 6+n*6
  omega

end Sizes
end
end FastLDMI.CounterAudit
