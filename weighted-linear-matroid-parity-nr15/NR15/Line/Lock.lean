import NR15.Line.Credit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}
variable {T : Caps} {C : Cut V R A}
variable {mn mx k' i' j' : ℕ} {rows : Rows} {d₀ : Heap} {ref₀ ref₁ : Ref F}
  {v₀ : Vector F} {μ : Span} {sens : Sensor F X} {base : X}

open Back
namespace Line
variable {M : Model R V A} {D₀ D₁ D₂ : Level M} {o₁ o₂ : Atlas R V A}
  {s₀ s₁ : Front.State F X} {f₀ f₁ f₂ : Film F}

variable {a₀ a₁ a₂ : Log F}
variable {box : Station D₀ Z Y} {u₀ u₁ u₂ : Y}
variable {J : Zone D₀ X} {g : Front.Book R V A sens} {idx idx₁ idx₂ : Index F}
variable {w₀ w₁ w₂ w₃ w₄ : Point M Y} {deck : Deck F} {l₀ l₁ l₂ : List (Job F)}
  {tariff : Rate (Back.State F X)}

def upperSet (m : Model R V A) (idx : Index F) (i : ℕ) :=
  (asleep m idx).filter fun j => i ≤ j

def frozen (J : Zone D₀ X) (T : Caps) (idx : Index F) (i : ℕ) :=
  ∑ j ∈ upperSet M idx i, reserveFee J T j

theorem frozen_le (J : Zone D₀ X) (T : Caps) (idx : Index F) (i : ℕ) :
    frozen J T idx i ≤ savings J T idx :=
  sum_le_sum_of_subset (filter_subset ..)

theorem frozen_mono (v : j ≤ i) : frozen J T idx i ≤ frozen J T idx j :=
  sum_le_sum_of_subset fun _ y => mem_filter.mpr
    ⟨(mem_filter.mp y).1,v.trans (mem_filter.mp y).2⟩

theorem frozen_step (v : active idx k = false) (x : k < M.tickets) (l : k < j) :
    frozen J T idx j + reserveFee J T k ≤ frozen J T idx k := by
  have h : k ∈ upperSet M idx k :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr x,v⟩,le_rfl⟩
  unfold frozen
  rw [←sum_erase_add _ _ h]
  refine Nat.add_le_add_right (sum_le_sum_of_subset ?_) _
  intro m y
  obtain ⟨r,t⟩ := mem_filter.mp y
  exact mem_erase.mpr ⟨(l.trans_le t).ne.symm,mem_filter.mpr ⟨r,l.le.trans t⟩⟩

theorem Motion.frozen_eq (e : Motion J box w₀ w₁ i) :
    frozen J T w₁.row i = frozen J T w₀.row i := by
  have u : upperSet M w₁.row i = upperSet M w₀.row i := by
    ext j
    simp only [upperSet,asleep,mem_filter]
    by_cases h : i ≤ j
    · rw [e.high j h]
    simp only [h,and_false]
  rw [frozen,frozen,u]

end Line
end NR15.WP
