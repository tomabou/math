import NR15.Line.Bind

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

/-- The caller takes responsibility for the ticket of its active
operand. A real, unmodified column can defer the check until a nonzero
entry is exposed. -/
def Permit (d : Level M) (o : Atlas R V A) (T : Caps) (i j : ℕ) :=
  (d.cut ≤ i → M.charged T i ∧ (M.ink i = true → M.sufficient o T j)) ∨
  (i ∈ leaders V M.old ∧ o.key i = o.key j)

def PaidTicket (d : Level M) (T : Caps) (i : ℕ) :=
  d.cut ≤ i → M.charged T i

theorem Permit.alias (e : Permit D₀ o T i j) (t : o.key j = o.key k) : Permit D₀ o T i k := by
  rcases e with w|w
  · exact .inl fun h => ⟨(w h).1,fun r => Full.alias ((w h).2 r) t⟩
  exact .inr ⟨w.1,w.2.trans t⟩

theorem Permit.defer (e : Permit D₀ o T (idOf f₀) (key f₀)) (x : Export J f₀ a) :
    Deferred J o T f₀ := by
  rcases e with v|v
  · left
    refine ⟨fun h => (v h).1,?_⟩
    intro h y
    change M.sufficient o T (D₀.key (idOf f₀))
    rw [←x.named];exact (v h).2 y
  exact .inr v

theorem Permit.force (e : Permit D₀ o T i j) (h : M.allow o T j)
    (f : M.bank o T) (u : k ∈ V) (t : o.key k = o.key j) (l : k < i) :
    D₀.cut ≤ i → M.charged T i ∧ (M.ink i = true → M.sufficient o T j) := by
  rcases e with w|⟨m,r⟩
  · exact w
  have y := Patron.funds f _ m _ u (r.trans t.symm) l
  exact fun _ => ⟨y,fun z => allowed_full h f m r z y⟩

theorem paid_win (e : PaidTicket D₀ T (idOf f₀)) (x : Export J f₀ a)
    (f : M.bank o T) (s : o.Agrees (key f₀) a)
    (v : M.prize T D₀.cut a b) (t : Best R (Pair V A a b) P) : given J o T f₀ := by
  have h := Award.full v M.dag M.heads (Patron.funds f) t x.low s
  rw [x.named] at h
  exact ⟨e,fun _ _ => h⟩

def levelFee (J : Zone D₀ X) (s : Log F) (i j : ℕ) (a : Col F) : ℕ := by
  classical
  exact liftFee J s i + liftFee J s j +
    (if Short R a D₀.cut then liftBonus J s i j else 0)

theorem levelFee_le (J : Zone D₀ X) (s : Log F) (i j : ℕ) (a : Col F) :
    levelFee J s i j a ≤ extra J s i j := by
  unfold levelFee extra;split <;> omega

theorem levelFee_ge (J : Zone D₀ X) (s : Log F) (i j : ℕ) (a : Col F) :
    liftFee J s i + liftFee J s j ≤ levelFee J s i j a := Nat.le_add_right ..

theorem levelFee_drop (h : ¬ Short R a D₀.cut) (J : Zone D₀ X) (s : Log F) (i j : ℕ) :
    levelFee J s i j a = liftFee J s i + liftFee J s j := by
  unfold levelFee;rw [ite_eq_right h,add_zero]

end Line
end NR15.WP
