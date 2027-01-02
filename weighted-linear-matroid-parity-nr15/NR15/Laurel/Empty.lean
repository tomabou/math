import NR15.Cedar.Match

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Laurel

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR15.Cedar NR15.Vote
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l t b o : ℕ} [NeZero n]
  {x y : Refill.File F} {i j a : Fin n} {c : F}
  {θ : Bool} {α : Spin.Structure (Fin n)} {π p s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H : Form F (Fin n → F)} {σ : Spin.Session F (Fin n)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {u v : Mem F}

open Matrix Module Skew

theorem silent (r : (Refill.tag x n).Feed Δ π H σ)
    (b : k < x.count) (a : ∀ i : Fin n, Selected x n k i → i ∉ Δ) :
    ∃ c : F, c ≠ 0 ∧ ∀ i, σ.input k i =
      if Selected x n k i then c * (Refill.tag x n).past k i else 0 := by
  let f := dotProductEquiv F (Fin n) ((Refill.tag x n).past k)
  let J := Chosen ([] : List (Fin n))
  haveI : IsEmpty J := ⟨fun j => List.not_mem_nil j.property⟩
  have g : oddMatrix H [] f = 0 := by
    ext i j
    cases i with
    | none => cases j with
      | none => rfl
      | some j => exact isEmptyElim (α:=J) j
    | some i => exact isEmptyElim (α:=J) i
  have d : ∀ i, (Refill.tag x n).past k i = f (axis F i) := fun _ => (dot_axis _ _).symm
  have y : Exactly Δ {i | (Refill.tag x n).zone k i} [] :=
    fun i => iff_of_false List.not_mem_nil (fun w => a i w.1 w.2)
  have w : (fun _ : Option J => (1:F)) ≠ 0 :=
    fun h => one_ne_zero (congrFun h none)
  obtain ⟨z,_,p,t⟩ := r.image k b [] (by simp) y f d _ (by rw [g];exact zero_mulVec _) w
  refine ⟨z none,fun h => p ?_,?_⟩
  · funext i
    cases i with
    | none => exact h
    | some j => exact isEmptyElim (α:=J) j
  intro i
  have e : Spin.raised H [] f z i = z none * (Refill.tag x n).past k i := by
    rw [Spin.raised,dite_eq_right List.not_mem_nil,d]
    rw [Finset.sum_eq_zero (fun j _ => isEmptyElim (α:=J) j),sub_zero]
  rw [t i,e]
  split_ifs with hx hy hy <;> first | rfl | exact absurd hx hy | exact absurd hy hx


end NR15.Laurel
