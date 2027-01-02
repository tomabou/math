import NR15.Peak.Reverse
import NR15.Peak.Cost
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Peak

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
variable {goal : Target F X n} {a₀ a₁ a₂ : Bank.Old F n} {b₀ b₁ b₂ : Bank.New F n}
  {P₁ : Bank.Page} {m₁ m₂ : Mem ℕ} {G₁ G₂ : Matrix (Fin n) (Fin n) F}
local notation "cost" => fun (y : Cabinet F) => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst y))))
variable {m₀ : Mem ℕ} {src : Meter.Source F n} {book : Mem Bank.Page} {S E : Set (Fin n)}
variable {W : (Fin n → F) →ₗ[F] (Fin n → F)}
  {U₀ U₁ : (Fin n → F) →ₗ[F] (Fin n → F)}

theorem default_price (w : Bank.Release r a₁ a₀ P₁ o)
    (m : Bank.Outcome goal r a₁ a₀ b₀ P₁ K M N G z v v' l₀ L₁)
    (active : ∀ j ∈ Bank.area r, r.hours j = P₁.2.1)
    (q : Back src a₀ b₀) (b : j = r.top j ∨ r.hours j = 0)
    (h : (G*b₀.change*r.change)⁻¹ j i ≠ 0) :
    (cost z) i ≤ a₁.price j + credit src a₁ j := by
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev] at h
  obtain ⟨b₅,f,t⟩ := mul_trace h
  have m₀ : j = b₅ := first b f
  subst b₅
  obtain ⟨l,f,t⟩ := mul_trace t
  have e := q _ _ f
  have c := child w src j
  have p : r.hours l = r.hours j :=
    r.equal _ _ (r.sub _ _ (internal_inverse m.before.localD _ _ f).symm)
  have g := reverse_time w m active t
  rw [w.cost] at e
  rw [w.money]
  have o : r.old j = r.price j + r.hours j := by
    rcases b with b|b
    · exact (congrArg r.old b).trans ((r.old_price j).trans
        (congrArg (fun k => r.price k + r.hours j) b.symm))
    rw [b,(drop_closed w.divided _ b).2.2,Int.ofNat_zero,add_zero]
  dsimp only at g ⊢
  omega


end NR15.Peak
