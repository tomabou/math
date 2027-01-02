import NR15.Flag.PaleFormula

/-! Two linear scans suffice for the local ordered basis. Defaults
are allowed on empty scans. Global saturation will exclude them. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pale
open NR53 Finset Submodule
open scoped Classical
variable {F V I : Type} [Field F] [AddCommGroup V] [Module F V]
  {r : I → ℕ} {a b : I → F} {f : I → Prop} {i j k : I}
  {u v : V} {P : Submodule F V}

def col (u v : V) (a b : I → F) (i : I) := a i • v - b i • u
def live (a b : I → F) (i : I) := a i ≠ 0 ∨ b i ≠ 0
def det (a b : I → F) (i j : I) := a i * b j - b i * a j

structure Picked (r : I → ℕ) (f : I → Prop) (a b : I → F) (i j : I) : Prop where
  initial : ∀ k, f k → live a b k → live a b i ∧ r k ≤ r i
  next : ∀ k, f k → det a b i k ≠ 0 → det a b i j ≠ 0 ∧ r k ≤ r j

theorem one (t : live a b i) (q : det a b i k = 0) (m : col u v a b i ∈ P) :
    col u v a b k ∈ P := by
  unfold det at q
  rcases t with t|t
  · apply (P.smul_mem_iff t).mp
    rw [show a i • col u v a b k = a k • col u v a b i by
      simp only [col,smul_sub,← mul_smul]
      rw [sub_eq_zero.mp q,mul_comm (a i),mul_comm (b i)]]
    exact P.smul_mem _ m
  apply (P.smul_mem_iff t).mp
  rw [show b i • col u v a b k = b k • col u v a b i by
    simp only [col,smul_sub,← mul_smul]
    rw [← sub_eq_zero.mp q,mul_comm (a i),mul_comm (b i)]]
  exact P.smul_mem _ m

theorem two (g : det a b i j ≠ 0)
    (m : col u v a b i ∈ P) (n : col u v a b j ∈ P) (k : I) : col u v a b k ∈ P := by
  have hv : v ∈ P := (P.smul_mem_iff g).mp (by
    rw [show det a b i j • v = b j • col u v a b i - b i • col u v a b j by
      simp only [det,col,sub_smul,smul_sub,← mul_smul]
      rw [mul_comm (b j) (a i),mul_comm (b j) (b i)]
      abel]
    exact sub_mem (P.smul_mem _ m) (P.smul_mem _ n))
  have hu : u ∈ P := (P.smul_mem_iff g).mp (by
    rw [show det a b i j • u = a j • col u v a b i - a i • col u v a b j by
      simp only [det,col,sub_smul,smul_sub,← mul_smul]
      rw [mul_comm (a j) (a i),mul_comm (a j) (b i)]
      abel]
    exact sub_mem (P.smul_mem _ m) (P.smul_mem _ n))
  exact sub_mem (P.smul_mem _ hv) (P.smul_mem _ hu)
end NR15.Flag.Ordered.Pale
