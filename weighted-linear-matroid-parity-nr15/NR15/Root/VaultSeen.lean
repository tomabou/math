import NR15.Root.VaultJoin

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Vault
open NR53 NR15.Run Finset NR15.Root.Port
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.RangeCheck NR53.Skew Matrix Schur
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {M K B : Matrix I I F} {S T U Q R X W : Finset I}
    {e : I → ℕ} {χ : I → Bool} {i j k : I} {o : ℕ} {D D₀ D₁ : Factors F}
    {n m q r a b : ℕ} {A L C : Grid F} {s t : Stack} {ids js : Mem ℕ}
    {δ η ε : ℝ}
variable {φ : Fin s.1 ≃ ↥Q} {z : Product F}
theorem Represents.visible (h : Represents e K S Q s φ z)
    (d : Visible D e K S) (u : Scope e S n) (x : Eliminated K Q B T) (t₀ : T ⊆ S) :
    Visible (joinAt D n s.1 z) e B T := by
  intro i bi j bj
  rw [join_cell D n s.1 z (u i (t₀ bi)) (u j (t₀ bj)),d i (t₀ bi) j (t₀ bj),
    x.factor bi bj,Matrix.mul_apply,← Equiv.sum_comp φ,dot]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [h.factor _ (t₀ bi),h.row _ (t₀ bj)]
  rfl

theorem Scope.sub (h : Scope e S n) (x : T ⊆ S) : Scope e T n :=
  fun _ a => h _ (x a)

theorem Visible.sub (h : Visible D e K S) (x : T ⊆ S) : Visible D e K T :=
  fun _ a _ b => h _ (x a) _ (x b)

theorem Visible.build (d : Visible D e K S) (u : Scope e S n) (q₀ : Q ⊆ S)
    (p : Pointed e Q s) (x : Eliminated K Q B T) (t₀ : T ⊆ S) (y : Alt K) :
    Visible (joinAt D n s.1 (Vault.build D s n)) e B T := by
  obtain ⟨φ,h⟩ := p.number
  exact (h.built d q₀ u x.regular y).visible d u x t₀

end NR15.Root.Vault
