import NR15.Root.DecayRich

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Decay
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

open Hall Cargo
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {S T X Q D U : Finset I}
    {h k d : I → I} {χ : I → Bool} {ρ : I → ℕ} {x y z : I} {i j n : ℕ}
    {R V H P J : Finset ℕ} {e e' : ℕ → Role I F} {t : Bool → I}


variable {f a : I → F}

variable (g : Yard K h Q) (p : UnitStar h x Q) (u : Filled K h Q f)
include g p u
theorem dim_one (b : f x = 0) (m : y ≠ x) (q : a ∈ slice Q f) : a y = 0 := by
  rw [←axis_dot (i:=y) (x:=a)]
  refine u _ ?_ _ q
  intro T t hit
  obtain ⟨j,v,r,c⟩ := p.subset t.2.1 (t.2.2.mono (subset_inter (Subset.refl T) t.1))
  rw [inter_eq_left.mpr t.1] at c
  have d : x ∈ T := by rw [c];simp
  have z : Rad K T (axis F x) := by
    refine ⟨on_axis d,?_⟩
    intro i m
    rw [mulVec,dot_axis,g.form.entry]
    have h := g.pin (t.1 m)
    rw [(p.2 _).mp (t.1 m)] at h
    rw [h,neg_zero]
  have e := hit _ z (by rw [dot_axis,b]) (by rw [axis_dot];exact Pi.single_eq_of_ne m _)
  exact one_ne_zero (α:=F) (by simpa [axis] using congrFun e x)

theorem high (v : y ∈ Q) (w : z ∈ Q) (m : y ≠ x) (n : z ≠ x) (c : y ≠ z) : f x ≠ 0 := by
  intro t
  have b := dim_one g p u t m (a:=f z • axis F y - f y • axis F z)
    ⟨by intro i m; simp only [Pi.sub_apply,Pi.smul_apply,on_axis v i m,on_axis w i m,smul_zero,sub_zero],by
      rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,dot_axis,dot_axis,smul_eq_mul,
        smul_eq_mul,mul_comm,sub_self]⟩
  have r : f z = 0 := by simpa [axis,c] using b
  have d := dim_one g p u t n (a:=axis F z) ⟨on_axis w,by rw [dot_axis,r]⟩
  exact one_ne_zero (α:=F) (by simpa [axis] using d)

omit g p u in
theorem catches (m : Ray K {x,y} f a) (d : f x ≠ 0) : a y ≠ 0 := by
  intro b
  have z : On {x} a := by
    intro i u
    by_cases c : i = y
    · exact c.symm ▸ b
    exact m.rad.1 i (by simpa [mem_insert,mem_singleton,c] using u)
  have p := Bay.singleton z
  have r := m.orth
  rw [p,dotProduct_smul,dot_axis,smul_eq_mul,mul_eq_zero,or_iff_left d] at r
  apply m.ne
  rw [p,r,zero_smul]

end NR15.Root.Decay
