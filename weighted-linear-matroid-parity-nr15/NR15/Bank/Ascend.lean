import NR15.Bank.Receipt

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


set_option maxHeartbeats 1200000 in
theorem Release.run (w : Release r a₁ a₀ P₁ o) (y₀ : Good goal a₀ b₀)
    (t : r.side = goal.color) :
    ∃ b₁ G m₀ L₁ k, Receipt goal r a₁ a₀ b₀ b₁ P₁ G m₀ L₁ k := by
  obtain ⟨v,l⟩ := w.current y₀
  have u : Corrected goal r.child r.price a₀.pile (transport r.change a₁.matrix)
      b₀.change (pinState r b₀,v) := patch l _
  obtain ⟨M,y,k⟩ := u.table
  have a := w.quiet
  rw [w.grid] at a
  have z₀ : Eligible r goal.task P₁.2.2 (pinState r b₀) v 0 P₁.2.1
      (transport b₀.change (transport r.change a₁.matrix)) M (b₀.change *ᵥ r.source) :=
    y.promote (root_fits u t w.home) w.hour a u.localD u.prices (root_color u t) (trial ..)
  have q : ∀ i, TrueDepth (piles n (pinState r b₀) i) := by
    obtain ⟨_,_,_,_,_,_,c,_,_⟩ := y.listed
    exact c.valid
  obtain ⟨G,N,path,L,h,c,b,v₁,v₂,v₄,v₃⟩ :=
    Crown.ascend w.mask z₀ u.localD u.prices (root_color u t) y₀.totals q
  exact ⟨_,G,_,L,_,_,M,N,_,v,_,path,
    ⟨rfl,u,z₀,y.listed,k,h,c,b,v₁,v₂,v₄,v₃⟩,rfl,rfl,rfl⟩


end NR15.Bank
