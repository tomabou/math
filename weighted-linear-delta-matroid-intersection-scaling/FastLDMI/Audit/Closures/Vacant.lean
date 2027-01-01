import FastLDMI.Audit.Peak.Wake
import FastLDMI.Audit.Closures.Update

/-!
# An actual shared all-false row for vacant tags

Allocate a third column of the address inventory. One store of the zero
literal per address suffices to initialize it, including off-page cells.
The two existing address fields and the list of occupied slots are still
computed. The extra writes fit in the original enumeration allowance.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Lanes
open LDMI Micro Arms.Dag Spool Control FastLDMI.Steps PeakAudit
noncomputable section
variable {n k : ℕ} (w : ℕ) (H : Finset (Fin n))

structure Installed (n : ℕ) where
  slots : Inventory n
  zero : Fin n → Bool

def gatherWithZero : (k : ℕ) → k ≤ n → Installed n → Evaluation (Installed n)
  | 0,_,a => ⟨a,[.compare,.branch,.jump]⟩
  | k+1,h,a =>
    let i : Fin n := ⟨k,h⟩
    let t := prepend H w a.slots i
    let q := gatherWithZero k (Nat.le_of_succ_le h)
      ⟨t.value,Function.update a.zero i false⟩
    ⟨q.value,[.compare,.branch,.index] ++ t.events ++ [.store,.jump] ++ q.events⟩

theorem gather_slots (h : k ≤ n) (a : Installed n) :
    (gatherWithZero w H k h a).value.slots = (gather H w k h a.slots).value ∧
      (gatherWithZero w H k h a).events.length ≤ 3+k*14 := by
  induction k generalizing a with
  | zero => exact ⟨rfl,le_rfl⟩
  | succ k ih =>
    have b : (prepend H w a.slots ⟨k,h⟩).events.length ≤ 9 := by
      unfold prepend; split <;> simp
    obtain ⟨t,c⟩ := ih (Nat.le_of_succ_le h)
      ⟨(prepend H w a.slots ⟨k,h⟩).value,Function.update a.zero ⟨k,h⟩ false⟩
    rw [gatherWithZero,gather]
    simp only [List.length_append,List.length_cons,List.length_nil]
    exact ⟨t,by omega⟩

theorem gather_bits (h : k ≤ n) (a : Installed n) (i : Fin n) :
    (gatherWithZero w H k h a).value.zero i = (if i.val < k then false else a.zero i) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [gatherWithZero]
    dsimp only
    rw [ih]
    simp only [Function.update_apply,Fin.ext_iff]
    split_ifs <;> first | rfl | omega

variable (old : Fin n → Option (ℕ × ℕ)) (bits : Fin n → Bool)

def install : Evaluation (Installed n) :=
  let t := gatherWithZero w H n le_rfl ⟨⟨[],old⟩,bits⟩
  ⟨t.value,[.load,.load,.literal,.allocate,.jump] ++ t.events⟩

def Primed (a : Installed n) :=
  Supplied H a.slots.items ∧ PeakAudit.Stored w a.slots ∧
    Matches H ⟨a.zero,none⟩ (Tag.vacant _)

theorem install_ok :
    let t := install w H old bits
    t.value.slots = (PeakAudit.prepare H w old).value ∧ Primed w H t.value ∧
      t.events.length ≤ (enumerate (numericOrder n) H).cost := by
  obtain ⟨e,c⟩ := gather_slots w H (k:=n) le_rfl ⟨⟨[],old⟩,bits⟩
  obtain ⟨a,b,_⟩ := PeakAudit.enumeration H w old
  refine ⟨e,⟨?_,?_,?_,rfl⟩,?_⟩
  · change Supplied H ((gatherWithZero w H n _ _).value.slots.items)
    rw [e]
    change Supplied H (PeakAudit.prepare H w old).value.items
    rw [a]
    exact supplied (numericOrder n) H
  · change PeakAudit.Stored w (gatherWithZero w H n _ _).value.slots
    rw [e]
    exact b
  · intro i _
    simp only [install,gather_bits,if_pos i.isLt,Tag.vacant]
    simp
  simp only [install,enumerate,List.length_append,List.length_cons,List.length_nil,
    Axis.length_eq,Fintype.card_fin]
  change _ ≤ 5+3+n*14
  omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Lanes
