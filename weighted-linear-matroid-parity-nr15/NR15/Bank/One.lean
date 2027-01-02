import NR15.Bank.Effect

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


def newAt (b₀ : New F n) (G : Matrix (Fin n) (Fin n) F) (r : Middle.Layer F n)
    (z : Cabinet F) : New F n :=
  ⟨z,G*b₀.change*r.change,Signals G b₀.rows⟩

theorem Release.bind (w : Release r a₁ a₀ P₁ o) (b₀ : New F n)
    (G : Matrix (Fin n) (Fin n) F) (z : Cabinet F) :
    surface a₁ (newAt b₀ G r z) = transport G (surface a₀ b₀) := by
  rw [surface,surface,w.grid,transport_comp,transport_comp]
  rfl

theorem Release.current (w : Release r a₁ a₀ P₁ o) (y₀ : Good goal a₀ b₀) :
    ∃ v, Corrected goal r.child r.price a₀.pile (transport r.change a₁.matrix)
      b₀.change (b₀.state,v) := by
  rw [← w.next,← w.cost,← w.grid]
  exact y₀.holds

theorem Release.correct (w : Release r a₁ a₀ P₁ o) (y₀ : Good goal a₀ b₀)
    (l : Corrected goal r.top r.old a₁.pile a₁.matrix (G*b₀.change*r.change) (z,v))
    (t : Internal r.top G) (s₀ : Sums (deck n z)) :
    Good goal a₁ (newAt b₀ G r z) := by
  obtain ⟨_,h⟩ := w.current y₀
  refine ⟨⟨v,?_⟩,s₀,y₀.pending.ascend w.signals h.localD t⟩
  rw [w.first,w.money]
  exact l

theorem Release.masked (w : Release r a₁ a₀ P₁ o) :
    Marked (area r) P₁.1 := w.mask

theorem Release.supply (w : Release r a₁ a₀ P₁ o)
    (k : (Repair.printed z).1.2 = d) (x : See d (area r) (currentPin n z) K v) :
    Supply r z K v := by
  intro i j g₁ u₀ v₀ b
  exact x _ u₀ _ ((area_top r i j v₀).mp u₀) (g₁.trans_eq k) b


end NR15.Bank
