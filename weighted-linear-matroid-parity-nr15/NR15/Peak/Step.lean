import NR15.Bank.Stamp
import NR15.Tier.SwVelocity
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

theorem velocity (w : Look A z P) (a : (TickMatrix w)⁻¹ j i ≠ 0) :
    (cost (hopBack z)) i ≤ (cost z) j + elapsed z := by
  have c := unfold_carries w.peel
  have d₁ : Repair.Carries w.price w.price (unfoldRows w.parts w.peel.coeff) := by
    rw [← show evalAt n (climb z).1.1.1.2 = w.price from w.priced]; exact c
  have b : Repair.Carries (cost z) (cost z) (slide w.guide) := by
    intro i j g
    rcases slide_cases w.guide g with rfl | ⟨a₀,rfl,_⟩
    · exact le_rfl
    exact (w.shear_tie i a₀).le
  rw [TickMatrix,Matrix.mul_inv_rev] at a
  obtain ⟨k,h,l⟩ := mul_trace a
  dsimp only
  rw [peel_price w]
  refine (d₁.inverse rfl _ _ l).trans (le_trans ?_ (add_le_add_left (b.inverse rfl _ _ h) _))
  rw [Look.price,Guide.advance,Guide.velocity]
  split_ifs <;> simp only [mul_neg,mul_one,mul_zero] <;> omega

theorem travel (e : Dawn.Foot q f z z' D G l₀) (v : G⁻¹ j i ≠ 0) :
    ∃ k, D⁻¹ j k ≠ 0 ∧ (cost z') i ≤ (cost z) k + leftTime z := by
  induction e with
  | stop _ l => exact ⟨i,v,by simp [l]⟩
  | step a _ _ ih =>
    obtain ⟨k,m,y⟩ := ih v
    rw [Matrix.mul_inv_rev] at m
    obtain ⟨l,v,h⟩ := mul_trace m
    have t := velocity a h
    have s := a.le
    rw [Look.spent] at y
    exact ⟨l,v,by omega⟩

theorem stuck (e : Dawn.Foot q f z z' D G l₀) (v : f i.val = false) :
    (cost z') i = (cost z) i := by
  induction e with
  | stop => rfl
  | step _ a _ ih => exact ih.trans (a.price_off v)


end NR15.Peak
