import NR53.RankFileRead

/-! The next live axis, or the sentinel, is enough to name an insertion gap. A script never needs a fresh global numbering. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree.Log
open Finset
variable {H n j a u k r c b : ℕ} {S U : Finset ℕ}
  {A B E K : Finset (Fin n)} {x y i : Fin n} {ρ τ : Fin n → ℕ} {σ : Fin n → Bool}
  {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
variable {t t' : Book} {d₀ : Edit} {q : Anchor} {bit : Bool}

def Gap (A : Finset (Fin n)) (ρ : Fin n → ℕ) (x : Fin n) (q : Anchor) : Prop :=
  (q = (false,0) ∧ ∀ i ∈ A, ρ i < ρ x) ∨
  ∃ j ∈ A, q = (true,j.val) ∧ ∀ i ∈ A, (ρ i < ρ j ↔ ρ i < ρ x)

theorem Shows.gap (d : Shows H S t σ A ρ) (e : Gap A ρ x q) :
    point t q ≤ tail t ∧ point t q < 2^H ∧
    (∀ i ∈ A, key t i < point t q ↔ ρ i < ρ x) := by
  rcases e with ⟨rfl,y⟩|⟨j,l,rfl,y⟩
  · exact ⟨le_rfl,d.view.file.small (mem_range.mpr d.count),
      fun i u => iff_of_true (d.stop i u) (y i u)⟩
  exact ⟨(d.stop j l).le,d.view.file.small (d.valid j l),
    fun i u => (d.order i u j l).trans (y i u)⟩

end NR53.OrderTree.Log
