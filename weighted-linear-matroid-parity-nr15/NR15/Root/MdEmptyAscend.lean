import NR15.Root.MdLinks
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Migrate
open NR15.Laurel

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR15.Cedar NR15.Vote
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l t b o : ℕ} [NeZero n]
  {x y : Refill.File F} {i j a : Fin n} {c : F}
  {θ : Bool} {α : Spin.Structure (Fin n)} {π p s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H : Form F (Fin n → F)} {σ : Spin.Session F (Fin n)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {u v : Mem F}

open NR53.Replace.Adaptive
local notation "same" => Function.Embedding.refl (Fin n)



open Matrix Module NR53.Skew NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Ledger
variable {m : ℕ} {ε : Fin n ↪ Fin m} {f₀ : Dual F (Fin m → F)} {K : Form F (Fin m → F)}
  {q : ℕ → ℤ} {ξ : Fin n → ℤ}

theorem blank_line (K : Form F (Fin m → F)) (g : Dual F (Fin m → F)) :
    KernelLine (oddMatrix K [] g) (oddVector K [] g) := by
  apply odd_line (by simp)
  intro h
  have v : vac (K.C 1) = 0 := congrFun h none
  rw [K.one,map_one] at v
  exact one_ne_zero v

theorem blank_return (d : ∀ i ∈ arm n x k, (Refill.tag x n).past k i = f₀ (axis F (ε i)))
    (y : Answered ε (arm n x k) K [] f₀ (σ.input t)) : Returns x σ k t := by
  obtain ⟨z,_,p,v⟩ := y (blank_line K f₀)
  let J := Chosen ([] : List (Fin m))
  haveI : IsEmpty J := ⟨fun j => List.not_mem_nil j.property⟩
  refine ⟨z none,fun h => p ?_,?_⟩
  · funext i
    cases i with
    | none => exact h
    | some j => exact isEmptyElim (α:=J) j
  intro i
  rw [v i]
  by_cases h : i ∈ arm n x k
  · rw [ite_eq_left h,ite_eq_left (show Selected x n k i from h)]
    rw [Spin.raised,dite_eq_right List.not_mem_nil,d i h]
    rw [Finset.sum_eq_zero (fun j _ => isEmptyElim (α:=J) j),sub_zero]
  rw [ite_eq_right h,ite_eq_right (show ¬Selected x n k i from h)]

theorem low_return
    (b : LowerRequest (same) (Refill.tag x n) π s H σ q Δ k t)
    (a : Disjoint (arm n x k) Δ) :
    σ.target t = (x.flags k).2.2.1 ∧ Returns x σ k t := by
  let g := dotProductEquiv F (Fin n) ((Refill.tag x n).past k)
  have d : ∀ i, (Refill.tag x n).past k i = g (axis F i) := fun _ => (dot_axis _ _).symm
  have y : Exactly Δ {i | (Refill.tag x n).zone k ((same) i)} [] :=
    fun i => iff_of_false List.not_mem_nil (fun w => Set.disjoint_left.mp a w.1 w.2)
  obtain ⟨eq,_,r⟩ := b.want [] (by simp) y
  refine ⟨?_,blank_return (ε:=(same)) (K:=H) (f₀:=g) (fun i _ => d i) ?_⟩
  · rw [eq];simp [weight];rfl
  intro k
  obtain ⟨z,v,p,u⟩ := r g d _ k
  refine ⟨z,v,p,fun i => ?_⟩
  exact (u i).trans (by split_ifs <;> first | rfl | contradiction)

end NR15.Root.Migrate
