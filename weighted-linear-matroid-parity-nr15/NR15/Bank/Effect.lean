import NR15.Bank.Board

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bank

open NR15.Ridge
open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : NR53.Repair.Actual.Middle.Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a b c : Deck F n} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}
variable {δ μ : Fin n → ℕ}
open Classical
variable {w : Look A z P}
variable {L₁ L₂ : List (Stroke F n)} {r₀ : Stroke F n}
variable {π ρ σ γ : Fin n → ℤ} {χ : Fin n → Bool}
open NR15.Crown NR15.Handoff
variable {S E : Set (Fin n)} {g g' : Fin n → Fin n}
  {ξ η : ℕ → Fin n → F} {m₀ : Mem ℕ}

variable {V W : ℕ → Fin n → F} {w₀ : Add r δ μ o ξ η}

variable {goal : Target F X n} {a₀ a₁ a₂ : Old F n} {b₀ b₁ b₂ : New F n}
  {P₁ : Page} {m₁ m₂ : Mem ℕ} {G₁ G₂ : Matrix (Fin n) (Fin n) F}


/-- Effect of an interval, including the most recent table of active contacts. -/
structure Effect (d : ℕ) (χ : Fin n → Bool) (a₀ a₁ : Old F n) (b₀ b₁ : New F n)
    (S : Set (Fin n)) (m₀ : Mem ℕ) (L₁ : List (Stroke F n))
    (G : Matrix (Fin n) (Fin n) F) (t : ℕ) : Prop where
  story : Journal.Story χ b₀.state b₁.state m₀ L₁ G t
  old : Inside S (hub b₀)
  now : Inside S (hub b₁)
  stays : Stays S G
  idle : ∀ i ∉ S, Quiet L₁ i
  costs : b₁.rows = Signals G b₀.rows
  table : surface a₁ b₁ = transport G (surface a₀ b₀)
  seen : See d S (hub b₁) (surface a₁ b₁) (active b₁)

namespace Effect
variable (w₁ : Effect d χ a₀ a₁ b₀ b₁ S m₁ L₁ G₁ t)
include w₁

theorem advance (s₁ : S ⊆ E) : Advance E S (hub b₀) (hub b₁) G₁ :=
  ⟨s₁,w₁.old,w₁.now,fun i h => ((w₁.idle i h).fixed w₁.story.axis.trail).1,w₁.stays⟩

theorem recent : Mouth.live (Avenue.future (deck n b₁.state) L₁) ⊆ S := by
  intro i v
  by_contra l
  obtain ⟨_,h,t⟩ := (w₁.idle i l).fixed w₁.story.axis.trail
  change 0 < high (deck n b₁.state) i - low (deck n b₁.state) i L₁ at v
  omega

theorem bigger (s₁ : S ⊆ E) (c₀ : Inside E (hub b₁)) : Inside E (hub b₀) := by
  intro i j k
  by_cases u : i ∈ S
  · exact iff_of_true (s₁ u) (s₁ ((w₁.old _ _ k).mp u))
  have h : j ∉ S := mt (w₁.old _ _ k).mpr u
  have y := w₁.advance s₁
  exact c₀ i j (by rw [y.idle _ u,y.idle _ h,k])

theorem merge (w₂ : Effect d χ a₁ a₂ b₁ b₂ E m₂ L₂ G₂ l) (e : S ⊆ E) :
    Effect d χ a₀ a₂ b₀ b₂ E (Journal.meet n m₁ m₂) (L₁++L₂) (G₂*G₁) (t+l) := by
  refine ⟨w₁.story.merge w₂.story,w₁.bigger e w₂.old,w₂.now,
    w₂.stays.comp (w₁.stays.monotone e),?_,?_,?_,w₂.seen⟩
  · intro i v r g
    exact (List.mem_append.mp g).elim (w₁.idle i (mt (@e i) v) r) (w₂.idle i v r)
  · rw [w₂.costs,w₁.costs,compose]
  rw [w₂.table,w₁.table,transport_comp]
end Effect


end NR15.Bank
