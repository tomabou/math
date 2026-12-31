import NR53.Upper
import NR53.OneGrade

/-! Any successful test selects at most one edge per hub.
A union of parts contributes evenly many selected coordinates. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H G : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} {R : Hubs D H} {T : Finset U} {z : I → F}

theorem success.inj (h : R.success z T) : Function.Injective (R.port T) := by
  let f := push (some none) none (old ∘ R.port T)
  let A := border (border D.B D.c) (cons 0 z)
  have q : Regular (A.submatrix f f) := by
    have e : A.submatrix f f =
        border (border (D.B.submatrix (R.port T) (R.port T)) (D.c ∘ R.port T))
          (cons 0 (z ∘ R.port T)) := by ext (_|_|_) (_|_|_) <;> rfl
    rw [e]; exact h
  intro i j e
  have m : f (old i) = f (old j) := congrArg old e
  exact Option.some.inj (Option.some.inj (injective_of_regular _ q m))

theorem distinct_tag (h : Function.Injective (R.port T)) :
    Function.Injective (fun i : ↥T => R.tag i) := by
  intro i j e
  have p : (i,true) = (j,true) := h (congrArg R.hub e)
  exact congrArg Prod.fst p

theorem port_tag (R : Hubs D H) (T : Finset U) (i : Ports T) :
    R.ofAxis (R.port T i) = R.tag i.1 := by
  rcases i with ⟨j,(_|_)⟩
  · rfl
  · exact R.own _

theorem port_even (R : Hubs D H) (T : Finset U) (μ : H → G) (g : G) :
    Even (Fintype.card {i : Ports T // μ (R.ofAxis (R.port T i)) = g}) := by
  let e : {i : Ports T // μ (R.ofAxis (R.port T i)) = g} ≃
      {j : ↥T // μ (R.tag j) = g} × Bool :=
    { toFun := fun i => (⟨i.1.1,by rw [← R.port_tag T i.1]; exact i.2⟩,i.1.2)
      invFun := fun j => ⟨(j.1.1,j.2),by rw [port_tag]; exact j.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_bool]
  exact Even.mul_left even_two _

theorem embed_region {μ : H → G} {g : G} {x : Ports T → F}
    (h : ∀ i, μ (R.ofAxis (R.port T i)) ≠ g → x i = 0) :
    ∀ i, μ (R.ofAxis i) ≠ g → embed (R.port T) x i = 0 := by
  intro i n
  rw [embed,Finset.sum_apply]
  apply sum_eq_zero
  intro j _
  by_cases e : i = R.port T j
  · subst i; rw [h _ n,zero_smul]; rfl
  · simp [axis,e]

end NR53.Skew.Hubs
