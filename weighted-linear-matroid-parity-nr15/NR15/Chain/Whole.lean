import NR15.Chain.Bound
import NR15.Handoff.Full
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chain

open NR53 Front Wedge Phys Repair NR15.Bank NR15.Ridge NR15.Handoff
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n b H N h J i k l m o t d R Q : ℕ}
 {a a₀ a₁ a₂ : Old F n} {b₀ b₁ b₂ : New F n} {z z' : Cabinet F}
 {p : Mouth.Scale} {S E U : Set (Fin n)} {χ : Fin n → Bool}
 {f : Mem Bool} {v w A V : Grid F} {m₀ m₁ m₂ : Mem ℕ}
 {G G₁ G₂ : Matrix (Fin n) (Fin n) F}
 {X : Type} {goal : Actual.Middle.Target F X n} {r : Actual.Middle.Layer F n}
 {ι : Type*} {T : ι → ℝ} {δ c₀ c₁ c₂ : ℝ} {book : Mem Page}
 {L L₁ L₂ L₃ : List (Stroke F n)}
 {κ : Spin.Archive F (Fin n)} {X₀ : List (Fin n)} {c : Deck F n} {σ : Fin n → ℤ}
variable {x : Task F} {y y₁ y₂ : Answer F} {s : Call F} {W : ℕ → Fin n → F}

variable {j u d₁ d₂ t₁ t₂ k₁ k₂ : ℕ} {E₁ E₂ S₁ S₂ : Set (Fin n)}

variable {Z : Grid F × Grid F}

abbrev Desk (F : Type) := Cabinet F × (Grid F × Grid F) × Grid F
abbrev Strip := ((Mouth.Scale × ℕ) × Mem Page) × (ℕ × ℕ) × ℕ
abbrev Query (F : Type) := Strip × Desk F

def strip (p : Mouth.Scale) (H : ℕ) (book : Mem Page) (i k R : ℕ) : Strip :=
  (((p,H),book),(i,k),R)

def startAt (u : Query F) : Task F :=
  (u.1,u.2.1,u.2.2.1.1,u.2.2.2)

def args (u : Query F) (y : Answer F) : Both F :=
  ((report (startAt u) y,dark (startAt u),mask (startAt u) (start (startAt u))),u.2.2.1)

def after (u : Query F) (y : Answer F) : Desk F :=
  (y.1.1,modify (args u y),use (report (startAt u) y) (axes (startAt u)) u.1.1.1.2 u.2.2.2)

structure Spend (δ : ℝ) (u : Query F) (z : Desk F) (y : Answer F)
    (v₀ v₁ v₂ t : ℝ) : Prop where
  runs : Result δ (startAt u) y v₀
  both : Done δ (args u y) v₁
  trial : Journal.PaidAt δ
    (ask (report (startAt u) y) (axes (startAt u)) u.1.1.1.2 u.2.2.2) v₂
  out : z = after u y
  pay : v₀ ≤ t ∧ v₁ ≤ t ∧ v₂ ≤ t

def Whole (δ : ℝ) : Run.Row (Query F) (Desk F) :=
  fun u z t => ∃ y v₀ v₁ v₂, Spend δ u z y v₀ v₁ v₂ t

theorem Spend.pos {u : Query F} {z : Desk F} {t : ℝ}
    (e : Spend δ u z y c₀ c₁ c₂ t) : 1 ≤ t := by
  have g : Tree δ (⟨startAt u,y,size (startAt u),c₀⟩ : Branch.Request (Task F) (Answer F)) :=
    e.runs
  exact le_trans (tree_time g) e.pay.1

end NR15.Chain
