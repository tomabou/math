import FastLDMI.Execution.Expression.Op

/-! Compare a key by its constructor alone. The supplied equality algorithm in the syntax has no operational role. -/

namespace FastLDMI.Steps
open Numeric Numeric.Entry Numeric.Entry.Code Evaluation
variable {K A B C I V T : Type} [Field K] {m n k : ℕ} {f : A → B}

def entryCompare {I : Type} (k : Key I) (x y : I) : Evaluation Bool :=
  match k with
  | .ix _ => ⟨decide (x = y),[.compare]⟩
  | .sum a b =>
    let q := match x,y with
      | .inl i,.inl j => entryCompare a i j
      | .inr i,.inr j => entryCompare b i j
      | _,_ => ⟨false,[]⟩
    ⟨q.value,[.tag,.tag,.compare,.branch] ++ q.events⟩

theorem entryCompare_exact (k : Key I) (x y : I) :
    ((entryCompare k x y).value = true ↔ x = y) ∧
    (entryCompare k x y).events.length = k.time x y := by
  induction k with
  | ix => exact ⟨decide_eq_true_iff,rfl⟩
  | sum a b u v =>
    cases x <;> cases y <;>
      simp [entryCompare,Key.time,fun i j => (u i j).1,fun i j => (v i j).1,
        fun i j => (u i j).2,fun i j => (v i j).2] <;> omega

def entrySame (k : Key I) (a b : Evaluation I) : Evaluation Bool :=
  let z := entryCompare k a.value b.value
  ⟨z.value,a.events ++ b.events ++ z.events⟩

theorem entrySame_exact {a b : Evaluation I} {x y : I}
    (e : DecidableEq I) (k : Key I) (u : a.Emits x m) (v : b.Emits y n) :
    (entrySame k a b).Emits (@decide (x = y) (e x y)) (m+n+k.time x y) := by
  obtain ⟨s,t⟩ := entryCompare_exact k x y
  simp only [Emits,entrySame,u.1,v.1,u.2,v.2,List.length_append,t,and_true]
  exact Bool.eq_iff_iff.mpr (s.trans decide_eq_true_iff.symm)

end FastLDMI.Steps
