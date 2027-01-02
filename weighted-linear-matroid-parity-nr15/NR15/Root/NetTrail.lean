import NR15.Root.LinearPair

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Net
open NR15.DP
variable {f g x y z w : I → F} {L M : List (Gate I F)}
  {P V R Q : Finset ℕ} {A : Columns F}
  {D : ℕ → I → F} {a b c d : Col F} {r : F} {i j k : ℕ}

def Links (D : ℕ → I → F) (P : Finset ℕ) (a : Col F) (x : I → F) :=
  ∀ i ∈ P, a i = D i ⬝ᵥ x

theorem Links.restrict (u : Links D Q a x) (h : P ⊆ Q) : Links D P a x := fun _ t => u _ (h t)

theorem Links.wedge (u : Links D Q a x) (v : Links D Q b y) (m : i ∈ Q) :
    Links D Q (Net.wedge a b i) (row x y (D i)) := by
  intro k t
  rw [Net.wedge,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,u i m,v i m,u k t,v k t,
    row,dotProduct_sub,dotProduct_smul,dotProduct_smul,dotProduct_comm x,dotProduct_comm y]

inductive Trail (V : Finset ℕ) (A : Columns F) (D : ℕ → I → F) :
    Finset ℕ → List (Gate I F) → Prop where
  | base (s : 0 ∉ V) (t : 1 ∉ V) : Trail V A D {0,1} []
  | snoc {P : Finset ℕ} {L : List (Gate I F)} {i : ℕ} {z : I → F}
      (prev : Trail V A D P L) (p : i ∈ V) (n : i ∉ P)
      (u : Links D P (A i) z) (m : ∀ j ∈ insert i P ∩ V, A j i = 0) :
      Trail V A D (insert i P) (L++[(z,D i)])

theorem Trail.pair (q : Trail V A D P L)
    (u : Links D P a x) (v : Links D P b y) :
    Pair V A a b P ↔ probe L (D 0) (D 1) x y ≠ 0 := by
  induction q generalizing a b x y with
  | base s t =>
    rw [start s t,u 0 (by simp),u 1 (by simp),v 0 (by simp),v 1 (by simp)]
    rfl
  | @snoc P L i z h p n t m ih =>
    rw [step n p m,ih t ((u.wedge v (mem_insert_self ..)).restrict (subset_insert ..)),
      concat_probe]
    rfl

end Net
end NR15.Root.Flag
