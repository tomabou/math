import NR15.Tier.HaInflate
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Log
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Phys Front NR15.Filtered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l b t r a d : ℕ} [NeZero n] [NeZero m]
  {i j : Fin n} {e : Fin m ↪ Fin n} {u v : Fin m} {w : Fin m → F} {x : Fin n → F}
  {A B : Matrix (Fin n) (Fin n) F} {X Y : Matrix (Fin m) (Fin m) F}
  {z g : Log.Book F} {entry : Log.Entry F} {f : Mem ℕ} {U V : Set (Fin n)}
  {ι : Type*} {T : ι → ℝ}


theorem Lifted.inflate (p : Lifted a X Y) (h : ∀ i, (e i).val < d ↔ i.val < a) :
    Lifted d (Forest.inflate e X) (Forest.inflate e Y) := by
  constructor
  · ext i j
    rw [restrictor,Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases b : i ∈ Set.range e ∧ j ∈ Set.range e
    · obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := b
      rw [inflate_at,inflate_at]
      have s := congrArg (fun M => M i j) p.left
      simpa [restrictor,h] using s
    have w : i ∉ Set.range e ∨ j ∉ Set.range e := not_and_or.mp b
    rw [(inflate_block _ _).outer w,(inflate_block _ Y).outer w]
    by_cases c : i = j
    · subst i;simp
    simp [c]
  ext i j
  rw [restrictor,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases b : i ∈ Set.range e ∧ j ∈ Set.range e
  · obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := b
    rw [inflate_at,inflate_at]
    have s := congrArg (fun M => M i j) p.right
    simpa [restrictor,h] using s
  have w : i ∉ Set.range e ∨ j ∉ Set.range e := not_and_or.mp b
  rw [(inflate_block _ _).outer w,(inflate_block _ Y).outer w]
  by_cases c : i = j
  · subst i;simp
  simp [c]

theorem Lifted.total (p : Lifted n A B) : A = B := by
  have h : restrictor n n F = 1 := by
    ext i j
    simp [restrictor,Matrix.diagonal_apply,Matrix.one_apply]
  simpa [h] using p.left

theorem block_lift (q : ∀ i ∈ U, A i = B i) (v : Block U B)
    (w : ∀ i j, A i j ≠ 0 → j ∈ U → i ∈ U) :
    Inside Uᶜ (A-B) := by
  intro i j t
  have h : i ∉ U := fun e => by
    rw [Matrix.sub_apply,q i e,sub_self] at t
    exact t rfl
  refine ⟨h,?_⟩
  intro r
  have z : A i j = 0 := Classical.byContradiction fun d => h (w _ _ d r)
  have y : B i j = 0 := Classical.byContradiction fun d => h (v.into d r)
  rw [Matrix.sub_apply,z,y,sub_self] at t;exact t rfl

theorem commute_extra {C : Matrix (Fin n) (Fin n) F} (u : Block U A) (g : Inside Uᶜ (B-C)) (v : Commute A C) :
    Commute A B := by
  have d : Disjoint U Uᶜ := disjoint_compl_right
  have s := (u.left g d).trans (u.right g d).symm
  rw [Matrix.mul_sub,Matrix.sub_mul,v.eq] at s
  exact sub_left_inj.mp s

end NR15.Log
