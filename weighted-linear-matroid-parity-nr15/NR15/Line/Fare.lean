import NR15.Line.Ledger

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

open Log

def firstPay (d : Level M) (s : Log F) (i : ℕ) :=
  if Fresh d s i then 2*d.fee i else 0

def bonus (d : Level M) (s : Log F) (i j : ℕ) :=
  if Fresh d s i ∧ Fresh d s j ∧ M.ink i = M.ink j then d.fee i else 0

def fare (d : Level M) (s : Log F) (i j : ℕ) :=
  firstPay d s i + firstPay d s j + bonus d s i j

theorem fee_eq (h : M.ink i = M.ink j) : D₀.fee i = D₀.fee j := congrArg M.energy h

theorem fare_symm (d : Level M) (s : Log F) (i j) : fare d s i j = fare d s j i := by
  unfold fare bonus
  rw [Nat.add_comm (firstPay d s i)]
  by_cases v : M.ink i = M.ink j
  · rw [fee_eq v];split_ifs <;> grind
  split_ifs <;> grind

theorem fare_old (w : ¬Fresh D₀ a₀ j) :
    fare D₀ a₀ i j = firstPay D₀ a₀ i := by simp [fare,firstPay,bonus,w]

theorem bonus_free (w : i ∈ a₀.used ∨ i < D₀.cut) : ¬Fresh D₀ a₀ i :=
  fun t => w.elim t.2 t.1.not_gt

theorem fare_zero (w : ¬Fresh D₀ a₀ j) (x : ¬Fresh D₀ a₀ i) :
    fare D₀ a₀ i j = 0 := by rw [fare_old w,firstPay,ite_eq_right x]

theorem fare_le : fare D₀ a₀ i j ≤ 3*D₀.fee i + 3*D₀.fee j := by
  unfold fare firstPay bonus
  split_ifs <;> omega

theorem fare_bound (z : ¬Fresh D₀ a₀ i) : fare D₀ a₀ i j ≤ 2*D₀.fee j := by
  rw [fare_symm,fare_old z,firstPay]
  split <;> omega

def Entries (d : Level M) (p : Atlas R V A) (T : Caps) (x y : Head F) :=
  Granted d p T x ∧ Granted d p T y

def FailPass (d : Level M) (p : Atlas R V A) (T : Caps) (x y : Head F) :=
  Entries d p T x y ∧ M.allow p T (name x)

structure Inquiry (d : Level M) (p : Atlas R V A) (s : Log F)
    (x y : Head F) (a b : Col F) : Prop where
  one : Letter d p x a
  two : Letter d p y b
  distinct : ticket x ≠ ticket y
  known : Same s x
  other : Same s y

theorem Inquiry.swap (h : Inquiry D₀ p a₀ x₁ x₂ a b) :
    Inquiry D₀ p a₀ x₂ x₁ b a := ⟨h.two,h.one,h.distinct.symm,h.other,h.known⟩

theorem Inquiry.next (h : Inquiry D₀ p a₀ x₁ x₂ a b) (v : p.Next q) :
    Inquiry D₀ q a₀ x₁ x₂ a b :=
  {h with one := h.one.later v,two := h.two.later v}

theorem Inquiry.valid (h : Inquiry D₀ p a₀ x₁ x₂ a b) (v : Valid D₀ p a₀) :
    Valid D₀ p (a₀.send D₀ x₁ x₂) :=
  (v.push h.one).push h.two

theorem Inquiry.covered (h : Inquiry D₀ p a₀ x₁ x₂ a b) (v : Covered D₀ q T a₀)
    (w : Entries D₀ q T x₁ x₂) : Covered D₀ q T (a₀.send D₀ x₁ x₂) :=
  (v.push w.1 h.one).push w.2 h.two

end Line
end NR15.WP
