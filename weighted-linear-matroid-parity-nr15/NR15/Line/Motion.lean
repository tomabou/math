import NR15.Line.Flow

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

def Retain (a b : Index F) := ∀ i, active a i = true →
    active b i = true ∧ anchor b i = anchor a i

theorem Retain.refl (v : Index F) : Retain v v := fun _ u => ⟨u,rfl⟩
theorem Retain.trans (a : Retain idx idx₁) (b : Retain idx₁ idx₂) : Retain idx idx₂ :=
  fun i x => let y := a i x; let z := b i y.1; ⟨z.1,z.2.trans y.2⟩
theorem Retain.before (a : Retain idx idx₁) (e : active idx₁ i = false) :
    active idx i = false :=
  Bool.eq_false_iff.mpr fun z => Bool.false_ne_true (e.symm.trans (a i z).1)

theorem Retain.record (v : active idx i = false) (x : Film F) :
    Retain idx (Back.record idx i x) := by
  intro j h
  have n : j ≠ i := fun r => Bool.false_ne_true (v.symm.trans (r ▸ h))
  dsimp only [Back.record,active,anchor];rw [store_other _ _ n];exact ⟨h,rfl⟩

def Slot (d : Level M) (p : Atlas R V A) (i : ℕ) : Prop :=
  d.cut ≤ i → p.Fresh (d.key i)

/-- A descent never overwrites an earlier saved value and keeps the
vacant private names of all other tickets that remain inactive. -/
structure Motion (J : Zone D₀ X) (box : Station D₀ Z Y) (s t : Point M Y) (i : ℕ) : Prop
    extends History J s.map t.map (box.log s.base) (box.log t.base) where
  retain : Retain s.row t.row
  high : ∀ j, i ≤ j → active t.row j = active s.row j
  free : ∀ j, j < M.tickets → j ≠ i → active t.row j = false →
    Slot D₀ s.map j → Slot D₀ t.map j

theorem Motion.change (w : Point M Y) (r : Reply F) :
    Motion J box w (w.change r) i :=
  ⟨.refl,.refl _,fun _ _ => rfl,fun _ _ _ _ => id⟩

theorem Motion.refl (w : Point M Y) : Motion J box w w i :=
  .change w w.out

theorem Motion.chain (e : Motion J box w₀ w₁ i) (t : Motion J box w₁ w₂ i) :
    Motion J box w₀ w₂ i :=
  ⟨e.toHistory.trans t.toHistory,e.retain.trans t.retain,
    fun j h => (t.high j h).trans (e.high j h),
    fun j l n f v => t.free j l n f (e.free j l n (t.retain.before f) v)⟩

theorem Motion.pass (e : Motion J box w₀ w₁ i) (u : i < k)
    (v : w₂.row = record w₁.row i f₀)
    (y : History J w₁.map w₂.map (box.log w₁.base) (box.log w₂.base))
    (s : active w₁.row i = false)
    (d : ∀ j, w₁.map.Fresh j → w₂.map.Fresh j) : Motion J box w₀ w₂ k := by
  have n : Retain w₁.row w₂.row := by rw [v];exact Retain.record s _
  refine ⟨e.toHistory.trans y,e.retain.trans n,?_,?_⟩
  · intro j m
    rw [v,← e.high j (by omega)]
    dsimp only [record,active];rw [store_other _ _ (show j ≠ i by omega)]
  intro j l _ a x h
  have r : j ≠ i := by
    rintro rfl;simp [v,record,active,store_same] at a
  exact d _ (e.free _ l r (n.before a) x h)

theorem Seal.slot (e : Seal D₀.start p q) (v : Slot D₀ p i) : Slot D₀ q i := by
  intro h
  exact e.keep _ (by rw [Level.extra h];omega) (v h)

end Line
end NR15.WP
