import NR15.Sponsor.Proof

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sponsor

open NR53 NR15.Run NR15.WP NR15.WP.Union Finset
variable {F X Y Z : Type} [Field F] [DecidableEq F]
  {n h i j k m l t u v r s : ℕ} {S H U V : Finset ℕ} {x : X}
  {w p q d f g : Mem ℕ} {e : ℕ → ℕ → ℕ} {a : Mem Bool}
  {b c : Pin}
variable {D : SetUp S H w e n h t a} {C : Cache S H w e n h t p b}
variable {lo hi M : ℕ} {O : Finset ℕ}
variable {R : Probe F X}
variable {o L K J : Mem ℕ} {hit : ℕ → ℕ → Bool} {Y₀ : Type} {y : Y}
  {z : Z} {B : Mem Bool}

/-- Output 0 means dead. A positive output is 1 plus the first successful index. -/
def sees (e : ℕ → ℕ → ℕ) (hit : ℕ → ℕ → Bool) (o : Mem ℕ) (i k : ℕ) : Bool :=
  if e i k = i then hit i k else decide (0 < o (e i k))

def real (w o : Mem ℕ) (i : ℕ) := if o i = 0 then w i else o i

structure Results (S : Finset ℕ) (w : Mem ℕ) (e : ℕ → ℕ → ℕ)
    (hit : ℕ → ℕ → Bool) (o : Mem ℕ) : Prop where
  le : ∀ i ∈ S, o i ≤ w i
  yes : ∀ i ∈ S, ∀ k, o i = k+1 → sees e hit o i k = true
  no : ∀ i ∈ S, ∀ k, k+1 < real w o i ∨ o i = 0 ∧ k < w i → sees e hit o i k = false

theorem Results.real_le (r : Results S w e hit o) (m : i ∈ S) :
    real w o i ≤ w i := by unfold real;split;exact le_rfl;exact r.le _ m

theorem Results.positive (D : DAG S H w e) (m : i ∈ S) :
    0 < real w o i := by unfold real;have := D.length _ m; split <;> omega

theorem Results.value (r : Results S w e hit o) (m : i ∈ S) (z : k < w i)
    (y : sees e hit o i k = true) : 0 < o i ∧ o i ≤ k+1 := by
  have y₀ : real w o i ≤ k+1 := le_of_not_gt fun u => Bool.false_ne_true ((r.no _ m _ (.inl u)).symm.trans y)
  have h' : o i ≠ 0 := fun v =>
    Bool.false_ne_true ((r.no _ m k (.inr ⟨v,z⟩)).symm.trans y)
  rw [real,ite_eq_right h'] at y₀;omega


end NR15.Sponsor
