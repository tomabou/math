import NR15.WP.Dispatch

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

/-- Static data from a single diagonal block and a table of admitted columns.
Only tickets in the domain are required to have a numerical interpretation. -/
structure Book (R V : Finset ℕ) (A : Columns F) (sens : Sensor F X) where
  dag : DP.Open R V A
  old : ℕ → ℕ
  heads : Heads V old
  hue : ℕ → Bool
  color : ℕ → Bool
  env : Mode X
  file : Mem (Slot F)
  count : ℕ
  domain : Finset ℕ
  val : Columns F
  window : Window R V hue env.1.2.1 env.1.2.2 env.2.1
  tiles : ∀ i ∈ V, i < env.1.2.2 → i ∈ domain
  bound : ∀ i ∈ domain, i < count
  code : ∀ i ∈ domain, ticket (file i).1 = i
  genuine : ∀ i ∈ domain, i < env.1.2.2 →
    i ∈ V ∧ name (file i).1 = i ∧ kind (file i).1 = color i ∧ val i = A i
  visible : ∀ i ∈ domain, env.1.2.2 ≤ i → ShowAt R (cap env.1.2.2 (vec (col (file i).1))) (val i)
  live : ∀ i ∈ domain, Present R (val i)
  mono : ∀ i ∈ domain, Only R hue (val i) (kind (file i).1)
  below : ∀ i ∈ domain, Short R (val i) env.1.2.2
  ending : ∀ i ∈ domain, (i < env.1.2.2 → old i = i) →
    EndAt (pane R env.1.2.1 env.1.2.2) (val i) (file i).2
  sense : ∀ i ∈ domain, i < env.1.2.2 →
    ShowAt (pane R env.1.2.1 env.1.2.2)
      (readAt (sens.value env.2.2) (direct F i)) (val i)

namespace Book
variable {g : Book R V A sens}
def lo (g : Book R V A sens) := g.env.1.2.1
def hi (g : Book R V A sens) := g.env.1.2.2
def amt (g : Book R V A sens) := g.env.1.1.2
def zone (g : Book R V A sens) := pane R g.lo g.hi
def ink (g : Book R V A sens) (i : ℕ) := kind (g.file i).1
def tag (g : Book R V A sens) (i : ℕ) := name (g.file i).1
def panel (g : Book R V A sens) (i : ℕ) := side g.env.2.1 (g.ink i)
def weight (g : Book R V A sens) (i : ℕ) := (g.panel i).1
def target (g : Book R V A sens) (i : ℕ) :=
  if i < g.hi then direct F i else raw (vec (col (g.file i).1)) g.hi

theorem index (e : i ∈ g.zone) : i ∈ g.domain :=
  g.tiles _ (g.window.sub e) (mem_pane.mp e).2.2

theorem small (e : i ∈ g.domain) : Short R (g.val i) i := by
  rcases lt_or_ge i g.hi with t|t
  · obtain ⟨h,_,_,w⟩ := g.genuine i e t
    rw [w]; exact short_old g.dag h
  exact (g.below i e).up t

theorem view (e : i ∈ g.domain) : ShowAt R (readAt A (g.target i)) (g.val i) := by
  unfold target
  split
  next m =>
    obtain ⟨h,_,_,w⟩ := g.genuine i e m
    rw [w];exact fun _ l => read_direct g.dag h l
  next m => rw [read_raw];exact g.visible i e (le_of_not_gt m)

theorem peek (e : i ∈ g.domain) :
    ShowAt g.zone (readAt (sens.value g.env.2.2) (g.target i)) (g.val i) := by
  unfold target
  split
  next t => exact g.sense i e t
  next t =>
    rw [read_raw]
    exact (g.visible i e (le_of_not_gt t)).smaller fun _ h => (mem_pane.mp h).1

theorem halt (g : Book R V A sens) (i : ℕ) (e : i ∈ V) (w : i < g.hi) :
    g.tag i = i ∧ g.ink i = g.color i ∧ g.val i = A i :=
  (g.genuine i (g.tiles i e w) w).2

theorem past (g : Book R V A sens) (i : ℕ) (e : i ∈ V) (w : i < g.hi) :
    g.old i ∈ g.domain :=
  g.tiles _ (g.heads.mem _ e) ((g.heads.low _ e).trans_lt w)
end Book

end Front
end NR15.WP
