import NR15.Tier.SzMove
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Petal
open NR53 Matrix Finset Classical Skew Skew.Hubs
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x v : I → F} {i j k l h : I} {r : H} {a b : F} {color : I → Bool}

variable {d : Bool} {f : I → F}

variable {B K : Matrix I I F} {c w : I → F} {p : I → ℤ} {α : ℤ}
  {σ : Option (I × I)}
variable {d₀ : ℕ} {fire : Prop}
variable {G M : Matrix I I F} {z y : I → F}

theorem Keeps.adjust (v : Keeps σ M) (u : M h = axis F h)
    (r : M i = axis F i - a • axis F h) (m : i ≠ h) (d : measure σ K c h ≠ 0) :
    factor σ (twist M K) (M *ᵥ c) h i = factor σ K c h i - a := by
  rw [factor,factor,ite_eq_right m,ite_eq_right m,v.slide r,v.fixed u,sub_div,
    mul_div_cancel_right₀ _ d]

theorem Keeps.advance (v : Keeps σ M) (u : M h = axis F h)
    (r : M i = axis F i - a • axis F h) (m : i ≠ h) (d : measure σ K c h ≠ 0) :
    offset σ (twist M K) (M *ᵥ c) h i = M *ᵥ offset σ K c h i := by
  change (twist M K i - factor σ (twist M K) (M *ᵥ c) h i • twist M K h) = _
  rw [twist_dot r,twist_axis u,v.adjust u r m d,← Matrix.mulVec_smul,
    ← Matrix.mulVec_sub]
  congr 1
  ext k
  simp only [offset,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

def Panel (R : Hubs D H) (K B : Matrix I I F) :=
  ∀ i j, R.ofAxis i ≠ R.ofAxis j → B i j = K i j

theorem Handle.body (q : Handle R color h σ) (v : Panel R K B)
    (a : InCore R h k) :
    measure σ B c k = measure σ K c k := by
  cases q with
  | direct => rfl
  | through i j t _ _ _ =>
    have b : R.ofAxis k ≠ R.ofAxis i :=
      fun e => t.other (e.symm.trans a)
    rw [measure,measure,slope,slope,v _ _ b,v k j (by rw [t.right];exact b)]

theorem Handle.force (q : Handle R color h σ) (v : Panel R K B)
    (a : InCore R h k) :
    factor σ B c h k = factor σ K c h k := by
  rw [factor,factor,q.body v a,q.body v (show InCore R h h from rfl)]

theorem Handle.row (q : Handle R color h σ) (v : Panel R K B)
    (a : InCore R h k) (b : ¬ InCore R h i) :
    offset σ B c h k i = offset σ K c h k i := by
  rw [offset,offset,v k i (fun e => b (e.symm.trans a)),
    v h i (fun e => b e.symm),q.force v a]

theorem Handle.nonzero (q : Handle R color h σ) (v : Panel R K B)
    (s : Scene R B c p α) : measure σ K c h ≠ 0 := by
  rw [← q.body v (show InCore R h h from rfl)]
  exact (lift_measure s q.ne).2.2

end NR15.Petal
