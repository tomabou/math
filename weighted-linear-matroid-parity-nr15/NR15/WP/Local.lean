import NR15.WP.Advance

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

namespace Front
open WP.Union

open Stack
variable {s₀ s₁ s₂ : State F X} {job : Job F} {w₀ : Word F X} {d₁ : Queue F} {m₀ : Msg F}
  {result : Measure.Answer F} {l₀ l₁ l₂ : List (Job F)}

variable {mode : Mode X} {ρ K : ℝ} {bound : Rate (State F X)}
  {y₁ y₂ : Z × Hub F}

variable {g : Book R V A sens} {u₀ u₁ u₂ : ℕ}
structure Query (g : Book R V A sens) (s : State F X) (i j : ℕ)
    (a : Col F) (v : Ref F) (k : ℕ) : Prop where
  fit : Fit g s
  big : Chief g s i
  little : Chief g s j
  lt : j < i
  nonzero : Present R a
  colored : Only R g.hue a (g.ink i)
  low : Short R a i
  top : Short R a g.hi
  stores : ShowAt g.zone (readAt (sens.value g.env.2.2) v) a
  start : k ≤ g.weight i
  skip : Beyond (g.panel i) k a (label s) j

def Main (g : Book R V A sens) (s : State F X) (i j : ℕ) :=
  Query g s i j (g.val i) (g.target i) (g.weight i)

theorem entry (h : Fit g s₀) (f : Chief g s₀ i) (l : Chief g s₀ j) (w : j < i) :
    Main g s₀ i j :=
  ⟨h,f,l,w,g.live _ f.mem,g.mono _ f.mem,Book.small f.mem,g.below _ f.mem,
    Book.peek f.mem,le_rfl,beyond_all _ _ _ _⟩

theorem Query.given (h : Query g s₀ i j a ref₀ k) :
    Measure.Given sens (testData s₀ i j ref₀ k) R V g.hue g.env.2.1 g.lo g.hi
      (label s₀) j a (g.val j) (g.ink i) (g.ink j) := by
  refine ⟨g.window,h.fit.panel,?_,h.colored,g.mono j h.little.mem,rfl,rfl,
    min_le_right ..,?_,?_,h.top,g.below _ h.little.mem,?_,?_⟩
  · change first s₀ = _
    rw [first,h.fit.mode];rfl
  · change Beyond (panel s₀ (tone s₀ i)) (min k (weight s₀ i)) a (label s₀) j
    rw [h.fit.panel,h.fit.weight,min_eq_left h.start]
    exact h.skip
  · change EndAt g.zone (g.val j) (tip s₀ j)
    rw [h.fit.tip];exact g.ending j h.little.mem (h.little.original h.fit)
  · change ShowAt g.zone (readAt (sens.value (board s₀)) ref₀) a
    rw [board,h.fit.mode];exact h.stores
  · change ShowAt g.zone (readAt (sens.value (board s₀)) (target s₀ j)) (g.val j)
    rw [board,h.fit.mode,h.fit.target]
    exact Book.peek h.little.mem

structure Step (g : Book R V A sens) (s : State F X) (i j : ℕ) (a : Col F)
    (v : Ref F) (k : ℕ) (t : Measure.Answer F) : Prop extends Query g s i j a v k where
  eq : t = trial sens s i j v k

theorem Query.step (h : Query g s₀ i j a ref₀ k) :
    Step g s₀ i j a ref₀ k (trial sens s₀ i j ref₀ k) := ⟨h,rfl⟩

namespace Step
variable (h₀ : Step g s₀ i j a ref₀ k result)
include h₀
theorem limit : k ≤ weight s₀ i := h₀.fit.weight.symm ▸ h₀.start

theorem test : Measure.Decision R V g.lo a (g.val j) result :=
  h₀.eq.symm ▸ h₀.given.ready.decide

theorem pure : Only R g.hue (Measure.secondVal result a (g.val j)) (g.ink i) :=
  h₀.eq.symm ▸ h₀.given.ready.pure

theorem agree (u : Includes p g.zone (label s₀) j m) :
    ∀ l ∈ R, l ∉ (p.group m).part → Measure.trim result a l = a l := by
  rw [h₀.eq]
  exact h₀.given.agree u

theorem extra : Measure.extra result =
    if Measure.coeff result = 0 then 0 else g.weight i+1 := by
  rw [paid_extra h₀.eq h₀.given,h₀.fit.weight]

theorem common (v : Measure.coeff result ≠ 0) : g.ink i = g.ink j := by
  rw [h₀.eq] at v
  exact h₀.given.ready.main.2.1 (h₀.given.ready.main.1.mp v)

theorem left : Measure.left result ≤ g.weight i := by
  rw [h₀.eq,← h₀.fit.weight]
  exact Measure.left_bound _ _ (min_le_right ..)

theorem toll :
    (due k result / g.amt + 1)*g.amt + Measure.left result ≤
      k+1+2*Measure.extra result+g.amt := by
  rw [← h₀.fit.rate]
  exact due_toll h₀.eq h₀.limit
end Step

end Front
end NR15.WP
