import FastLDMI.Execution.Expression.Tables

/-! A scalar cursor covers each key exactly once. At a tagged union the two recursively initialized subranges write to a common table indexed by the full key. -/

namespace FastLDMI.Steps
open Numeric Numeric.Entry Numeric.Entry.Code Evaluation
variable {K A B C I V T : Type} [Field K] {m n k : ℕ} {f : A → B}

def entryCursor {J : Type} (k : Key J) : LDMI.Axis J :=
  match k with
  | .ix m => numberRange m
  | .sum a b => .sum (entryCursor a) (entryCursor b)

theorem entry_write_once (k : Key I) (i : I) :
    letI := addressEq (entryCursor k)
    (entryCursor k).indices.count i = 1 :=
  unique_write _ _

variable [DecidableEq I]

def scatter (p : I → Evaluation B) {J : Type} (k : Key J)
    (loc : J → I) (s : I → Option B) : Evaluation (I → Option B) :=
  match k with
  | .ix _ =>
    let z := untilEnd (fun y i => deposit p y (loc i)) 0 s
    ⟨z.value,[.load,.index,.store] ++ z.events⟩
  | .sum a b =>
    let u := scatter p a (fun i => loc (.inl i)) s
    let v := scatter p b (fun i => loc (.inr i)) u.value
    ⟨v.value,u.events ++ v.events ++ [.store,.store]⟩

theorem deposit_walk (p : I → Evaluation B) (s : I → Option B) (l : List I) :
    (walk (deposit p) s l).value = l.foldl (store (fun i => (p i).value)) s := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    rw [walk,List.foldl_cons,ih]
    rfl

theorem deposit_trace [DecidableEq A] (p : I → Evaluation B) (loc : A → I)
    (s : I → Option B) (t : A → Option B) (l : List A) :
    (walk (fun y i => deposit p y (loc i)) s l).events =
      (walk (deposit (fun i => p (loc i))) t l).events := by
  induction l generalizing s t with
  | nil => rfl
  | cons i l ih =>
    rw [walk,walk,ih _ (deposit (fun i => p (loc i)) t i).value]
    rfl

end FastLDMI.Steps
