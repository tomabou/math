import NR15.Capture.Row

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Capture


open NR53 Matrix Finset Module Skew NR53.Branched
open NR53.Wedge NR53.Wedge.Spin
open scoped Classical symmDiff
variable {F : Type} [Field F] {r p n m : ℕ}
  {A : Mat F r p} {J V K : Selection p} {S T : Selection r}
  {a : Layout p S n} {b : Layout p T m}
  {D : Chart.Marks F}
  {u v : Ext F (Fin n → F) →ₗ[F] F}
  {x y : Ext F (Fin n → F)} {B : Wedge.Form F (Fin n → F)}
  {z w : Fin n → F} {i j : Fin n} {L : Set (Fin n)}
local notation "Vec" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F


theorem expand (u : Test) (x : W) (f : Dual F (Fin n → F)) :
    u (cut f x) = ∑ i, f (axis F i) * input u x i := by
  conv => lhs; rw [← sum_dual f]
  simp [map_sum,map_smul,LinearMap.sum_apply,input]

theorem natural (B : Wedge.Form F (Fin n → F)) (x : W) :
    output (scalarRow B) x = physical B *ᵥ input (scalarRow B) x := by
  funext i
  rw [show output (scalarRow B) x i = scalarRow B (cut (B.val (axis F i)) x) by
    change vac (B.C (gen F (axis F i) * x)) = vac (B.C (cut (B.val (axis F i)) x))
    rw [B.expand,B.C_cut,map_add,map_mul,vac_gen,zero_mul,zero_add]]
  exact expand .. 

theorem recovered (B : Wedge.Form F (Fin n → F)) (z : Vec) :
    input (scalarRow B) (gen F z) = z := by
  funext i
  change vac (B.C (cut (coord F i) (gen F z))) = _
  rw [show gen F z = gen F z * 1 from (mul_one _).symm,cut_gen,cut_one,mul_zero,sub_zero]
  simp [coord]

theorem on_generator (h : ∀ i ∉ L, z i = 0) : OnAxes L (gen F z) := by
  rw [← sum_vec z,map_sum]
  apply Finset.sum_induction _ _ (fun _ _ => OnAxes.add) OnAxes.zero
  intro i _
  rw [map_smul]
  by_cases b : i ∈ L
  · exact OnAxes.scale _ (by simpa [basisElt] using (OnAxes.left b (.unit (F:=F))))
  · rw [h i b,zero_smul];exact .zero

theorem canonical :
    Curve A J a (scalarRow B) ↔ Chart.Balance A J a (physical B) := by
  constructor
  · intro f z g
    have h : OnAxes (axes a) (gen F z) :=
      on_generator (fun i k => g i (fun j e => k (.inl ⟨j,e.symm⟩))
        (fun j e => k (.inr ⟨j,e.symm⟩)))
    have x₀ := f _ h
    rwa [natural,recovered] at x₀
  intro f x e
  rw [natural]
  apply f
  intro i b c
  refine zero_input _ e ?_
  rintro (⟨j,rfl⟩|⟨j,rfl⟩)
  · exact b j rfl
  · exact c j rfl

end NR15.Capture
