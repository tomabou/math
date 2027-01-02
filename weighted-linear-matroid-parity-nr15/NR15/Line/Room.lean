import NR15.Line.Dispatch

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

instance (m : Model R V A) (T : Caps) (i : ℕ) : Decidable (m.charged T i) := by
  unfold Model.charged;infer_instance

def admissible (J : Zone D₀ X) (T : Caps) :=
  (range M.tickets).filter fun i => J.on i ∧ M.charged T i

def remainder (J : Zone D₀ X) (T : Caps) (s : Log F) :=
  ∑ i ∈ admissible J T \ s.used, 3 * D₀.fee i

def liftFee (J : Zone D₀ X) (s : Log F) (i : ℕ) :=
  if J.top.cut ≤ i then firstPay D₀ s i else 0

def liftBonus (J : Zone D₀ X) (s : Log F) (i j : ℕ) :=
  if J.top.cut ≤ i ∧ J.top.cut ≤ j then bonus D₀ s i j else 0

def extra (J : Zone D₀ X) (s : Log F) (i j : ℕ) :=
  liftFee J s i + liftFee J s j + liftBonus J s i j

def outlay (J : Zone D₀ X) (s : Log F) (i : ℕ) :=
  if i < J.top.cut ∧ Log.Fresh D₀ s i then 3 * D₀.fee i else 0

theorem transported (J : Zone D₀ X) (s : Log F) (i j : ℕ) :
    fare D₀ s i j ≤ extra J s i j + outlay J s i + outlay J s j := by
  unfold fare extra outlay liftFee liftBonus firstPay bonus
  by_cases t : M.ink i = M.ink j
  · rw [fee_eq (D₀:=D₀) t]
    simp only [t, and_true]
    split_ifs <;> grind
  simp only [t, and_false, ite_false]
  split_ifs <;> grind

theorem remainder_mono (v : a₀.Rises a₁) :
    remainder J T a₁ ≤ remainder J T a₀ :=
  sum_le_sum_of_subset (sdiff_subset_sdiff (Subset.refl _) v.sub)

theorem rem_one (v : a₀.Rises a₁) (e : i < M.tickets)
    (p : D₀.cut ≤ i → M.charged T i) (t : i ∉ a₀.used → D₀.cut ≤ i → i ∈ a₁.used) :
    remainder J T a₁ + outlay J a₀ i ≤ remainder J T a₀ := by
  unfold outlay
  split
  next w =>
    have y : i ∈ admissible J T \ a₀.used :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr e,⟨w.2.1,w.1⟩,p w.2.1⟩,w.2.2⟩
    have u : admissible J T \ a₁.used ⊆ (admissible J T \ a₀.used).erase i := by
      intro j h
      refine mem_erase.mpr ⟨?_,sdiff_subset_sdiff (Subset.refl _) v.sub h⟩
      rintro rfl
      exact (mem_sdiff.mp h).2 (t w.2.2 w.2.1)
    unfold remainder
    rw [← sum_erase_add _ _ y]
    exact Nat.add_le_add_right (sum_le_sum_of_subset u) _
  exact remainder_mono v

theorem rem_send (e : Export J f₀ a) (t : Export J f₁ b) (u : idOf f₀ ≠ idOf f₁)
    (x : given J o T f₀) (d : given J o T f₁) :
    remainder J T (a₀.send D₀ (J.head f₀) (J.head f₁)) + fare D₀ a₀ (idOf f₀) (idOf f₁) ≤
      remainder J T a₀ + extra J a₀ (idOf f₀) (idOf f₁) := by
  have h := rem_one (J:=J) (Log.Rises.push a₀ D₀ (J.head f₀)) e.small x.paid
    (fun _ w => (Log.pushed ..).mpr (.inr ⟨rfl,w⟩))
  have m := rem_one (J:=J) (Log.Rises.push (a₀.push D₀ (J.head f₀)) D₀ (J.head f₁))
    t.small d.paid (fun _ w => (Log.pushed ..).mpr (.inr ⟨rfl,w⟩))
  have j : idOf f₁ ≠ ticket (J.head f₀) := u.symm
  have v : outlay J (a₀.push D₀ (J.head f₀)) (idOf f₁) = outlay J a₀ (idOf f₁) := by
    simp [outlay,Log.Fresh,Log.pushed,j];split_ifs <;> grind
  rw [v] at m
  have z := transported J a₀ (idOf f₀) (idOf f₁)
  unfold Log.send;omega

end Line
end NR15.WP
