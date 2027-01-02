import NR15.Flag.DebtCollect

/-! A valuation on the actual numerical traversal. A segment
certificate needs the transition law only while a copy persists. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Debt
open NR53 Finset
open scoped Classical
variable {A B C D i j k l m n o p r s t u v w : ℕ}
variable {X Y Z : Rule} {q : ℕ → ℕ}

open NR15.Flag.Journal NR15.Flag.Lane
variable {F : Type} [Field F] [DecidableEq F] {x y : Book F} {S : Finset Piece}


def rule (x : Book F) : Rule :=
  fun a b u => ∀ i, liveSpan x i a b →
    ∃ y : ℕ → Marks.Spot, ∀ j < b,
      Visible (record x (a+j)).1 (key x (a+j) i) (y j) (y (j+1)) (u (a+j))

def accounts (u : cover (rule x) 0 (Journal.depth x) S) : Accounts x S where
  first := Piece.start
  last := Piece.start
  low := Piece.start
  high d := d.start+d.count
  use := Piece.amount
  cover t h := by
    obtain ⟨d,m,g⟩ := u.2 t (Nat.zero_le _) (by omega)
    exact ⟨d,m,g.imp_right (fun p => Or.inr p)⟩
  path d m i a b l r z := by
    by_cases t : b = 0
    · exact ⟨fun _ => ⟨False,0,0,0⟩,fun j q => False.elim (by omega)⟩
    have h := (u.1 _ m).resolve_left (by omega)
    obtain ⟨y,w⟩ := h a b l r i z
    refine ⟨y,fun j v => ?_⟩
    have e : d.start ≤ a+j ∧ a+j < d.start+d.count := by omega
    rw [Piece.covered e]
    exact w _ v

theorem mass (u : cover (rule x) 0 (Journal.depth x) S) :
    A*S.card + B*(∑ i ∈ range (Journal.depth x), (accounts u).mass i) ≤
      ∑ d ∈ S, Piece.price A B d := by
  unfold Accounts.mass
  rw [sum_comm]
  unfold Piece.price
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm _ A,← mul_sum]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (sum_le_sum
    (fun d _ => Piece.total d _))) _

theorem minimize (A B : ℕ) (x : Book F) :
    ∃ S : Finset Piece, ∃ u : cover (rule x) 0 (Journal.depth x) S,
      A*S.card + B*(∑ i ∈ range (Journal.depth x), (accounts u).mass i) ≤
        value (rule x) A B 0 (Journal.depth x) := by
  obtain ⟨S,h,e⟩ := (optimal (rule x) A B 0 (Journal.depth x)).collect
  exact ⟨S,h,(mass h).trans e⟩

end NR15.Flag.Debt

