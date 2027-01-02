import NR15.Control.Loop

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Control


open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {S X Y Z : Type} 
  {g h i j m n k d : ℕ} {μ δ σ : ℝ}

namespace Loop
variable (a : Loop F S X) {p : I → S} {u : I → ℕ} (v : ∀ i, a.ok (p i))
include v

theorem run :
    Paced F (fun i => (a.encode (p i),u i)) (fun i => a.encode (a.reach (p i) (u i)))
      (fun i => 1 + a.charge (p i) (u i)) (fun i => a.level (p i)) := by
  let b (i : I) (j : ℕ) := a.encode (a.reach (p i) j)
  let t (i : I) (j : ℕ) := a.fee (a.reach (p i) j)
  have l (i) : 0 ≤ a.charge (p i) (u i) :=
    (Nat.cast_nonneg _).trans (a.enough (v i) _)
  refine Paced.amortized (n:=u) (s:=b) (U:=t)
    (fun i => le_add_of_nonneg_right (l i)) (fun i j _ => a.one _ (a.legal (v i) _)) 1
    (fun i => ?_) Paced.input.snd Paced.input.fst ?_
  · rw [Nat.cast_one,one_mul]
    exact le_add_of_nonneg_left zero_le_one
  let r (j : Tick u) := a.reach (p j.1) j.2.val
  have c := a.paid.pull (fun j : Tick u => ⟨r j,a.legal (v j.1) _⟩)
  have y := c.cap (P:=fun j => a.level (p j.1)) (fun j => a.limit (v j.1) _)
  exact (Paced.input.snd.seq y).congr (fun j => congrArg a.encode (a.reach_next ..).symm)

theorem issue {input : I → Y} {T : I → ℝ} {Q : I → ℕ}
    (first : Paced F input (fun i => a.encode (p i)) T Q)
    (limit : Paced F input u T Q)
    (budget : ∀ i, 1 + a.charge (p i) (u i) ≤ T i)
    (res : ∀ i, a.level (p i) ≤ Q i) :
    Paced F input (fun i => a.encode (a.reach (p i) (u i))) T Q :=
  (first.pair limit).seq (((a.run (u:=u) v).mono budget).cap res)

end Loop

end NR15.Control
