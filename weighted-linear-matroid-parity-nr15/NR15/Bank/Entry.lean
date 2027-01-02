import NR15.Bank.Read
import NR15.Bank.Stamp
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


theorem Receipt.single (q₀ : Receipt goal r a₁ a₀ b₀ b₁ P₁ G m₀ L₁ k)
    (w₁ : Release r a₁ a₀ P₁ o) (y₀ : Good goal a₀ b₀)
    (s₀ : See goal.rows (area r) (hub b₀) (surface a₀ b₀) v)
    (t₀ : Window b₀.rows v' o d 1) :
    RunOne ((P₁,b₀.state),v,v',d) (b₁.state,m₀) k := by
  obtain ⟨C,M,N,z,V,V',l₀,u,rfl,rfl,rfl⟩ := q₀
  have c : C = surface a₀ b₀ := by rw [u.value,surface,w₁.grid]
  have h : (Repair.printed b₀.state).1 = (n,goal.rows) := u.before.width
  have s : Supply r (pinState r b₀) C v :=
    w₁.supply (d:=goal.rows) (congrArg Prod.snd h) (by rw [c];exact s₀)
  have e := Journal.once (z:=pinState r b₀) (n:=n) (congrArg Prod.fst h) u.settled.tape
    (u.visit v s)
  unfold RunOne job
  dsimp only
  rw [h]
  dsimp only
  rw [t₀.select w₁.signals y₀.pending u.before.localD w₁.mask]
  exact e


end NR15.Bank
