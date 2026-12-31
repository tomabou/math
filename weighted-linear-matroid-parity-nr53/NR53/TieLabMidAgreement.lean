import NR53.TieLabMidCosted

/-! Tight feasibility of the current visible contracts on each group is the condition needed at the next merge. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
variable {F U H Y : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {E : A.Resolution}
  {q : Fin n → Y} {K D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} {t : U → F} {i j : Fin n} {k : H}
variable [DecidableEq F] {P₀ : H → FamilyOut F (Fin n)}
  {z z' : Cabinet F} {d P Q : Fin n → ℤ} {u α : ℤ}
  {J G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {color : Fin n → Bool}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {h : Fin n → Pile F} {l : Fin n → Fin n} {s p f : Fin n → ℤ}
  {C : Matrix (Fin n) (Fin n) F} {L : Set (Fin n)} {y : Fin n → Fin n → F}
  {X : Type} {τ : Reprice.Task X n}
variable {a R T : ℕ} {v v' : Grid F}

def SoundAt (q : Fin n → Y) (p : Fin n → ℤ) (l : Fin n → Fin n)
    (K : Matrix (Fin n) (Fin n) F) :=
  ∀ i j, q i = q j → l i ≠ l j → K i j ≠ 0 → 0 ≤ p i + p j

def Proper (n : ℕ) (z : Cabinet F) :=
  ∀ i : Fin n, (Repair.printed z).2.1 i.val = (currentPin n z i).val

theorem Proper.known (a : InputOK A (Repair.printed z)) : Proper n z := by
  intro i
  rw [(Phys.printed a).1]
  exact a.hub i

theorem rect_unique (a : Rect z v K) (b : Rect z v J) : K = J := by
  ext i j
  exact (a.edge i j).symm.trans (b.edge i j)

theorem exposed (a : Stacked A z P₀)
    (v : Uncut J root (piles n z) (Wedge.home A) B.B C M) (g : AgreesOn q C K) :
    SoundAt q (evalAt n z.1.1.1.2) (currentPin n z) K := by
  intro i k e b m
  rw [(Phys.printed a.root.data).1] at b
  rw [← g _ _ e,v.exterior b] at m
  exact a.root.pair i k m

end NR53.Repair.Actual.Middle
