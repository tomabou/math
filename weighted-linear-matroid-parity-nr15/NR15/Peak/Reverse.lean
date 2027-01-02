import NR15.Peak.Row
import NR15.Peak.Step
import NR15.Meter.State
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

variable (w₀ : Bank.Release r a₁ a₀ P₁ o)
    (a₃ : Bank.Outcome goal r a₁ a₀ b₀ P₁ K M N G z v v' l₀ L₁)
include w₀ a₃

theorem reverse_time (active : ∀ j ∈ Bank.area r, r.hours j = P₁.2.1) (h : G⁻¹ j i ≠ 0) :
    (cost z) i ≤ (cost b₀.state) j + r.hours j := by
  obtain ⟨z',e,m⟩ := a₃.motion
  have w := a₃.eligible.fit
  have d : (Repair.printed z').1 = (Repair.printed (Bank.pinState r b₀)).1 := by
    have k := a₃.settled.tape
    rw [m] at k
    exact k
  have u := w.forward 0 P₁.2.1 (Dawn.quiet P₁.1 v)
  have f := (w.across d).back P₁.2.1
  rw [← m] at f
  change (cost (Dawn.lit P₁.1 (Bank.pinState r b₀) v 0 P₁.2.1 P₁.2.2)) =
    Middle.gauge r.sign (r.delta P₁.2.1) (cost b₀.state) at u
  obtain ⟨s,t⟩ := revert_row h a₃
  by_cases b : j ∈ Bank.area r
  · obtain ⟨k,g,l⟩ := travel e h
    rw [inv_one,Matrix.one_apply] at g
    have a : j = k := of_not_not fun t => g (ite_eq_right t)
    subst k
    rw [active j b]
    change evalAt n z'.1.1.1.2 i ≤ _ + (P₁.2.1 : ℤ) at l
    simp only [u,f,Middle.gauge,s,t] at l
    dsimp only
    omega
  have p : P₁.1 j.val = false := Bool.eq_false_iff.mpr (mt (w₀.mask j).mp b)
  have a := same_index a₃.settled.unit
    ((Bank.quiet a₃.proven.follows p).identity a₃.proven.moved) h
  subst i
  have l := stuck e p
  change evalAt n z'.1.1.1.2 j = _ at l
  simp only [u,f,Middle.gauge] at l
  dsimp only
  omega


end NR15.Peak
