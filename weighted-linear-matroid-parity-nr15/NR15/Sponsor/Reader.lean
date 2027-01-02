import NR15.Sponsor.Grant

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

structure Probe (F X : Type) [Field F] [DecidableEq F] where
  edge : X → ℕ → ℕ → ℕ
  width : X → ℕ
  cell : Quick F (fun x : X × ℕ × ℕ => width x.1) (fun x => edge x.1 x.2.1 x.2.2)

variable {B : Y → ℕ} {R : Probe F X} {A : Y → Mem Bool} {P W : Y → Mem ℕ}
  {T I J L : Y → ℕ} {E : Y → X} {K : Y → Pin}

theorem probe (a₀ : Quick F B E) (a₁ : Quick F B I) (a₂ : Quick F B J)
    (v : ∀ y, R.width (E y) ≤ B y) :
    Quick F B (fun y => R.edge (E y) (I y) (J y)) :=
  (a₀.pair (a₁.pair a₂)).after R.cell v

theorem delay (a₀ : Quick F B E) (v : ∀ y, R.width (E y) ≤ B y)
    (a₁ : Quick F B W) (a₂ : Quick F B T) (a₃ : Quick F B P) (a₄ : Quick F B I) :
    Quick F B (fun y => wait (W y) (R.edge (E y)) (T y) (P y) (I y)) := by
  have k := (a₂.pair (a₃.pair a₄)).thenFixed (g:=fun x => top x.1 x.2.1 x.2.2) (by circuit)
  have j := probe (R:=R) a₀ a₄ k v
  let f := fun x : Mem ℕ × ℕ × Mem ℕ × ℕ × ℕ =>
    if x.2.2.1 x.2.2.2.1 < x.2.1 * x.1 x.2.2.2.1 ∧
      x.2.2.1 x.2.2.2.2 < x.2.1 * x.1 x.2.2.2.2 then x.2.2.2.2 else x.2.2.2.1
  exact (a₁.pair (a₂.pair (a₃.pair (a₄.pair j)))).thenFixed (show Fixed F f by unfold f;simp only [ite_and];circuit)

theorem rise (a₀ : Quick F B E) (v : ∀ y, R.width (E y) ≤ B y)
    (a₁ : Quick F B W) (a₂ : Quick F B T) (a₃ : Quick F B P) (a₄ : Quick F B I)
    (a₅ : Quick F B A) :
    Quick F B (fun y => up (W y) (R.edge (E y)) (T y) (A y) (P y) (I y)) := by
  have j := delay (R:=R) a₀ v a₁ a₂ a₃ a₄
  exact (a₅.pair (a₄.pair j)).thenFixed
    (g:=fun x : Mem Bool × ℕ × ℕ => if x.1 x.2.1 then x.2.1 else x.2.2) (by circuit)

theorem find (a₀ : Quick F B E) (v : ∀ y, R.width (E y) ≤ B y)
    (a₁ : Quick F B W) (a₂ : Quick F B T) (a₃ : Quick F B P) (a₄ : Quick F B I)
    (a₅ : Quick F B A) (a₆ : Quick F B L) (a₇ : Quick F B K) (u : ∀ y, L y ≤ B y) :
    Quick F B (fun y => dest (W y) (R.edge (E y)) (T y) (A y) (P y) (L y) (K y) (I y)) := by
  have s₀ := rise (R:=R) a₀ v a₁ a₂ a₃ a₄ a₅
  have s₁ := (a₆.pair (a₇.pair s₀)).after quick_lead u
  have s₂ := delay (R:=R) a₀ v a₁ a₂ a₃ s₁
  have s₃ := rise (R:=R) a₀ v a₁ a₂ a₃ s₂ a₅
  exact (a₅.pair (s₀.pair (s₁.pair s₃))).thenFixed (g:=fun x : Mem Bool × ℕ × ℕ × ℕ =>
    if x.1 x.2.1 then (if x.1 x.2.2.2 then x.2.2 else (x.2.2.2,x.2.2.2)) else (x.2.1,x.2.1))
      (by circuit)


end NR15.Sponsor
