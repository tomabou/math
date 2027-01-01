import FastLDMI.Execution.Expression.Tags
import FastLDMI.Execution.Number.Single

/-! A sum-keyed table consists of two segments. Each segment is filled by its own loop, then the two references are stored together. -/

namespace FastLDMI.Steps
open Numeric Numeric.Entry Numeric.Entry.Code Evaluation
variable {K A B C I V T : Type} [Field K] {m n k : ℕ} {f : A → B}

def entryTable {I : Type} (k : Key I) (p : I → Evaluation B) : Evaluation (I → B) :=
  match k with
  | .ix _ => numberTable p
  | .sum a b =>
    let u := entryTable a (fun i => p (.inl i))
    let v := entryTable b (fun i => p (.inr i))
    ⟨Sum.elim u.value v.value,u.events ++ v.events ++ [.store,.store]⟩

theorem entryTable_exact (k : Key I) {p : I → Evaluation B} {g : I → B} {s : I → ℕ}
    (h : ∀ i, (p i).Emits (g i) (s i)) :
    (entryTable k p).Emits g (k.visit s) := by
  induction k with
  | ix => exact numberTable_exact h
  | sum a b u v =>
    obtain ⟨eu,tu⟩ := u (p:=fun i => p (.inl i)) (g:=fun i => g (.inl i))
      (s:=fun i => s (.inl i)) (fun i => h (.inl i))
    obtain ⟨ev,tv⟩ := v (p:=fun i => p (.inr i)) (g:=fun i => g (.inr i))
      (s:=fun i => s (.inr i)) (fun i => h (.inr i))
    constructor
    · simp only [entryTable,eu,ev]
      funext i
      cases i <;> rfl
    rw [entryTable,Key.visit]
    simp only [List.length_append,tu,tv]
    rfl

theorem entryTable_fetch (k : Key I) (p : I → Evaluation B) (i : I) :
    entryOp (K:=K) .read ((entryTable k p).value,i) = ⟨(p i).value,[Event.fetch]⟩ := by
  have h : ∀ j, (p j).Emits (p j).value (p j).events.length := fun _ => ⟨rfl,rfl⟩
  rw [(entryTable_exact k h).1]
  rfl

theorem entryMask_exact {p : Fin m → Evaluation Bool} {g : Fin m → Bool} {s : Fin m → ℕ}
    (h : ∀ i, (p i).Emits (g i) (s i)) :
    (numberMask p).Emits (Finset.univ.filter (fun i => g i)) (Scaling.Code.visits m s) :=
  numberMask_exact h

end FastLDMI.Steps
