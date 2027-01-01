import FastLDMI.Audit.DigitSteps.Atoms

/-! # A forward loop with a primitive cursor and an explicit visit record -/

namespace FastLDMI.Scaling.DigitSteps
set_option maxHeartbeats 155000

variable {A B C : Type} {m : Nat}


variable {Z : Type}

/-- The counter can operate only on a growing table or one Boolean. -/
inductive Mode : Type → Type → Type 1 where
  | tab {B : Type} : Mode B (Array B)
  | all : Mode Bool Bool

def Mode.next {B Z : Type} (mode : Mode B Z) : Z → B → Z :=
  match mode with
  | .tab => fun a y => a.push y
  | .all => fun a y => a && y

def Mode.receipt {B Z : Type} (mode : Mode B Z) (i : Nat) : Z → B → Op :=
  match mode with
  | .tab => fun _ _ => .store i
  | .all => fun a y => .accumulate i a y

/-- The guard is a comparison of the cursor with the size. In particular
it does not consult the accumulator. A table has capacity `m` at entry. -/
def walk (mode : Mode B Z) (p : Fin m → Local B) (i : Nat) (s : Z) : Local Z :=
  if hi : i < m then
    let z := p ⟨i,hi⟩
    let q := walk mode p (i+1) (mode.next s z.value)
    ⟨q.value,[.check i true,.address i] ++ z.log ++
      [mode.receipt i s z.value,.increment i] ++ q.log⟩
  else ⟨s,[.check i false,.close]⟩
termination_by m-i
decreasing_by omega

/-- Certificate for the entire body traversal in index order. The
`next` rule includes the complete trace of the body at that index. -/
inductive Visits (mode : Mode B Z) (p : Fin m → Local B) :
    List (Fin m) → Z → Z → List Op → Prop where
  | stop (s : Z) : Visits mode p [] s s [.check m false,.close]
  | next (i : Fin m) (s : Z) {is : List (Fin m)} {z : Z} {l : List Op}
      (rest : Visits mode p is (mode.next s (p i).value) z l) :
      Visits mode p (i::is) s z ([.check i.val true,.address i.val] ++ (p i).log ++
        [mode.receipt i.val s (p i).value,.increment i.val] ++ l)

theorem tail_index {i : Nat} (h : i < m) :
    (List.finRange m).drop i = (⟨i,h⟩ : Fin m) :: (List.finRange m).drop (i+1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h : i < (List.finRange m).length),
    List.getElem_finRange]
  rfl

/-- The list of indices in this assertion is a specification. The
interpreter itself uses only the counter and the bound. -/
theorem walk_visits (mode : Mode B Z) (p : Fin m → Local B) (i : Nat) (s : Z) (h : i ≤ m) :
    Visits mode p ((List.finRange m).drop i) s (walk mode p i s).value (walk mode p i s).log := by
  rw [walk]
  by_cases hi : i < m
  · rw [dif_pos hi,tail_index hi]
    exact .next ⟨i,hi⟩ s (walk_visits mode p (i+1) _ hi)
  · rw [dif_neg hi,List.drop_of_length_le (by simpa using Nat.ge_of_not_lt hi :
      (List.finRange m).length ≤ i)]
    have same : i = m := by omega
    subst i
    exact .stop s
termination_by m-i
decreasing_by omega

variable {mode : Mode B Z} {p : Fin m → Local B} {is : List (Fin m)} {s z : Z} {l : List Op}

theorem Visits.value (h : Visits mode p is s z l) :
    z = is.foldl (fun a i => mode.next a (p i).value) s := by
  induction h with
  | stop => rfl
  | next _ _ _ ih => exact ih

theorem Visits.length (h : Visits mode p is s z l) :
    l.length = 2 + (is.map fun i => (p i).cost + 4).sum := by
  induction h with
  | stop => rfl
  | next i _ _ ih =>
    simp only [List.length_append,List.length_cons,List.length_nil,
      List.map_cons,List.sum_cons,Local.cost] at ih ⊢
    omega

theorem all_visits (mode : Mode B Z) (p : Fin m → Local B) (s : Z) :
    Visits mode p (List.finRange m) s (walk mode p 0 s).value (walk mode p 0 s).log := by
  simpa using walk_visits mode p 0 s (Nat.zero_le m)

theorem walk_time (mode : Mode B Z) (p : Fin m → Local B) (s : Z) :
    2 + (walk mode p 0 s).cost = Code.visits m (fun i => (p i).cost) := by
  unfold Local.cost Code.visits
  rw [(all_visits mode p s).length]
  exact (Nat.add_assoc 2 2 _).symm

end FastLDMI.Scaling.DigitSteps
