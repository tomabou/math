import FastLDMI.Execution.Expression.Reduce

/-! The field sum needs only one current address and an accumulator. No list of indices or of field elements is materialized. -/

namespace FastLDMI.Steps
open Numeric Numeric.Entry Numeric.Entry.Code Evaluation
variable {K A B C I V T : Type} [Field K] {m n k : ℕ} {f : A → B}

def sumCursor (p : Fin m → Evaluation K) (i : ℕ) (a : K) : Evaluation K :=
  if h : i < m then
    let b := p ⟨i,h⟩
    let z := sumCursor p (i+1) (a + b.value)
    ⟨z.value,[.branch,.fetch] ++ b.events ++ [.field,.index] ++ z.events⟩
  else
    ⟨a,[.branch]⟩
termination_by m - i

theorem sumCursor_eq (p : Fin m → Evaluation K) (n i : ℕ) (h : i+n = m) (a : K) :
    sumCursor p i a =
      entryReduce p a ((List.finRange n).map (fun j => ⟨i+j.val,by omega⟩)) := by
  induction n generalizing i a with
  | zero =>
    rw [sumCursor,dif_neg (by omega)]
    rfl
  | succ n ih =>
    rw [sumCursor,dif_pos (by omega),List.finRange_succ,List.map_cons,List.map_map,
      entryReduce]
    have e : (fun j : Fin n => (⟨i+1+j.val,by omega⟩ : Fin m)) =
        (fun j : Fin n => ⟨i+j.succ.val,by omega⟩) := by
      funext j
      exact Fin.ext (by simp only [Fin.val_succ];omega)
    simp only [ih (i+1) (by omega),e,Function.comp_def]
    rfl

theorem entrySum_direct (p : Fin m → Evaluation K) :
    entrySum p =
      let z := sumCursor p 0 0
      ⟨z.value,[Event.literal,Event.load,Event.index] ++ z.events⟩ := by
  have e : (fun j : Fin m => (⟨0+j.val,by omega⟩ : Fin m)) = id := by
    funext j
    exact Fin.ext (Nat.zero_add _)
  rw [sumCursor_eq p m 0 (zero_add _),e,List.map_id]
  rfl

end FastLDMI.Steps
