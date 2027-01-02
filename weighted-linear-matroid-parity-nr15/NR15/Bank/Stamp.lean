import NR15.Bank.Ascend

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


namespace Receipt
variable (q₀ : Receipt goal r a₁ a₀ b₀ b₁ P₁ G m₀ L₁ k)
    (w₁ : Release r a₁ a₀ P₁ o) (y₀ : Good goal a₀ b₀)
include q₀ w₁ y₀

theorem valid (t : r.side = goal.color) : Good goal a₁ b₁ := by
  obtain ⟨K,M,N,z,v,v',l₀,u,rfl,_,_⟩ := q₀
  have h := u.value
  subst K
  exact w₁.correct y₀ (u.before.close w₁.divided t u.settled u.carries u.old)
    u.settled.localG u.proven.sums

theorem effect :
    Effect goal.rows goal.color a₀ a₁ b₀ b₁ (area r) m₀ L₁ G P₁.2.1 := by
  obtain ⟨K,M,N,z,v,v',l₀,u,rfl,rfl,_⟩ := q₀
  have e : K = surface a₀ b₀ := by rw [u.value,surface,w₁.grid]
  have l := localized w₁.mask u.proven u.settled u.listed
  have w : (Repair.printed z).1.2 = goal.rows := by
    rw [u.settled.tape,show (Repair.printed (pinState r b₀)).1 = _ from u.before.width]
  refine ⟨?_,l.before,l.after,l.fixed,fun _ h => inactive w₁.mask u.proven h,
    rfl,w₁.bind ..,?_⟩
  · have c := Journal.page u.settled u.listed u.proven u.count y₀.totals
    have k : shade n (pinState r b₀) = goal.color := u.before.side
    rw [k] at c
    exact ⟨c.axis,c.travel,c.stored,c.before,c.after,c.size⟩
  rw [w₁.bind,← e]
  exact displayed w₁.mask w₁.one u.shown w

end Receipt


end NR15.Bank
