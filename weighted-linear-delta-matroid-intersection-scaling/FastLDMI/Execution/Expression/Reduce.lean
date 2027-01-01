import FastLDMI.Execution.Expression.Tables

/-! Field reduction uses one running register. Each iteration performs the test, index read, numerical body, field addition into the register and cursor advance. -/

namespace FastLDMI.Steps
open Numeric Numeric.Entry Numeric.Entry.Code Evaluation
variable {K A B C I V T : Type} [Field K] {m n k : ℕ} {f : A → B}

def entryReduce (p : Fin m → Evaluation K) : K → List (Fin m) → Evaluation K
  | a, [] => ⟨a,[.branch]⟩
  | a, i::is =>
    let b := p i
    let z := entryReduce p (a + b.value) is
    ⟨z.value,[.branch,.fetch] ++ b.events ++ [.field,.index] ++ z.events⟩

theorem entryReduce_exact {p : Fin m → Evaluation K} {g : Fin m → K} {s : Fin m → ℕ}
    (h : ∀ i, (p i).Emits (g i) (s i)) (a : K) (l : List (Fin m)) :
    (entryReduce p a l).Emits (a + (l.map g).sum)
      (1 + (l.map (fun i => s i + 4)).sum) := by
  induction l generalizing a with
  | nil => simp [Emits,entryReduce]
  | cons i l ih =>
    obtain ⟨v,t⟩ := ih (a + g i)
    simp only [Emits,entryReduce,(h i).1,(h i).2,List.map_cons,List.sum_cons,v,t,
      List.length_append,List.length_cons,List.length_nil,add_assoc]
    exact ⟨trivial,by omega⟩

def entrySum (p : Fin m → Evaluation K) : Evaluation K :=
  let z := entryReduce p 0 (List.finRange m)
  ⟨z.value,[.literal,.load,.index] ++ z.events⟩

theorem entrySum_exact {p : Fin m → Evaluation K} {g : Fin m → K} {s : Fin m → ℕ}
    (h : ∀ i, (p i).Emits (g i) (s i)) :
    (entrySum p).Emits (∑ i, g i) (Scaling.Code.visits m s) := by
  obtain ⟨v,t⟩ := entryReduce_exact h 0 (List.finRange m)
  have e := List.sum_toFinset g (List.nodup_finRange m)
  rw [List.toFinset_finRange] at e
  simp only [Emits,entrySum,Scaling.Code.visits,v,t,List.length_append,List.length_cons,
    List.length_nil,zero_add,e]
  exact ⟨trivial,by omega⟩

end FastLDMI.Steps
