import FastLDMI.Execution.Control.Use

/-! Loop markers record the extent, current index, actual key and next cursor. An empty loop still tests its end. -/

namespace FastLDMI.Steps.Arithmetic
open Numeric Numeric.Machine Evaluation
variable {A B C : Type} {m n b a i j t u v : ℕ}

def rows (key : Fin m → Fin m) (step : B → Fin m → Evaluation B)
    (z : B → Fin m → Sheet) : B → List (Fin m) → Sheet
  | _, [] => mark [.branch] [m]
  | y, i::is =>
    mark [.branch,.fetch] [i.val,(key i).val] ++ z y i ++
    mark [.store,.index] [i.val+1] ++ rows key step z (step y i).value is

def loop (key : Fin m → Fin m) (step : B → Fin m → Evaluation B)
    (z : B → Fin m → Sheet) (y : B) : Sheet :=
  mark [.load,.index,.store] [m] ++ rows key step z y (List.finRange m)

variable {key : Fin m → Fin m} {step : B → Fin m → Evaluation B} {z : B → Fin m → Sheet}

theorem erase_rows (h : ∀ y i, erase (z y i) = (step y i).events)
    (y : B) (l : List (Fin m)) :
    erase (rows key step z y l) = (walk step y l).events := by
  induction l generalizing y with
  | nil => rfl
  | cons i l ih => rw [rows,walk,erase_join,erase_join,erase_join,h,ih,erase_mark,erase_mark]

theorem erase_loop (h : ∀ y i, erase (z y i) = (step y i).events)
    (p : Evaluation B) :
    p.events ++ erase (loop key step z p.value) =
      (accumulate (numberRange m) p step).events := by
  rw [loop,erase_join,erase_mark,erase_rows h]
  simp only [accumulate,List.append_assoc]
  rfl

theorem within_loop {ok : B → Prop} {y : B} (hb : m ≤ b) (s : ok y)
    (stepOk : ∀ w i, ok w → Within b (z w i) ∧ ok (step w i).value) :
    Within b (loop key step z y) := by
  rw [loop,within_join]
  refine ⟨within_mark _ (by simp [hb]),?_⟩
  generalize List.finRange m = l
  induction l generalizing y with
  | nil => exact within_mark _ (by simp [hb])
  | cons i l ih =>
    rw [rows,within_join,within_join,within_join]
    obtain ⟨u,v⟩ := stepOk y i s
    have e := i.isLt
    have f := (key i).isLt
    exact ⟨⟨⟨within_mark _ (by simp;omega),u⟩,within_mark _ (by simp;omega)⟩,ih v⟩

end FastLDMI.Steps.Arithmetic
