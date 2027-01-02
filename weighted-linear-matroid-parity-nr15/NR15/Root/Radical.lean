import NR15.Root.DNS

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}
  {S T Q U : Finset I}


def Rad (K : Matrix I I F) (S : Finset I) (x : I → F) :=
  On S x ∧ ∀ i ∈ S, (K *ᵥ x) i = 0
def Flat (K : Matrix I I F) (S : Finset I) :=
  ∀ f : I → F, ∃ x, Rad K S x ∧ f ⬝ᵥ x = 0 ∧ x ≠ 0
def Hit (K : Matrix I I F) (S : Finset I) (f g : I → F) :=
  ∀ x, Rad K S x → f ⬝ᵥ x = 0 → g ⬝ᵥ x = 0 → x = 0
structure Ray (K : Matrix I I F) (S : Finset I) (f x : I → F) : Prop where
  rad : Rad K S x
  orth : f ⬝ᵥ x = 0
  ne : x ≠ 0
  gen : ∀ y, Rad K S y → f ⬝ᵥ y = 0 → ∃ t : F, y = t • x

theorem Rad.block (u : Rad K S x) : Schur.block K S *ᵥ cut S x = 0 := by
  rw [← u.1.block_mul]
  exact funext fun j => u.2 j j.property

theorem Rad.dot (u : Rad K S x) (g : On S y) : y ⬝ᵥ K *ᵥ x = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases m : i ∈ S
  · rw [u.2 _ m,mul_zero]
  rw [g i m,zero_mul]

theorem Rad.ann (u : Rad K S x) (a : Alt K) (g : On S y) : x ⬝ᵥ K *ᵥ y = 0 := by
  rw [a.skew,u.dot g,neg_zero]

theorem Rad.of_block (u : On S x) (v : Schur.block K S *ᵥ cut S x = 0) : Rad K S x := by
  rw [← u.block_mul] at v
  exact ⟨u,fun i m => congrFun v ⟨i,m⟩⟩

theorem Rad.smul (u : Rad K S x) (r : F) : Rad K S (r • x) :=
  ⟨fun i m => by simp [u.1 _ m],fun i m => by simp [mulVec_smul,u.2 _ m]⟩

theorem Rad.sub (u : Rad K S x) (v : Rad K S y) : Rad K S (x-y) :=
  ⟨u.1.sub v.1,fun i m => by simp [mulVec_sub,u.2 _ m,v.2 _ m]⟩

theorem dot_cut (u : On S x) (f : I → F) :
    f ⬝ᵥ x = cut S f ⬝ᵥ cut S x := by
  change (∑ i, f i * x i) = ∑ i : S, f i.val * x i.val
  rw [← sum_subtype S (fun _ => Iff.rfl) (fun i => f i * x i)]
  exact (sum_subset (subset_univ S) fun i _ m => by rw [u i m,mul_zero]).symm

theorem nz_dot (n : x ≠ 0) : ∃ f, f ⬝ᵥ x ≠ 0 := by
  obtain ⟨i,p⟩ := Function.ne_iff.mp n
  exact ⟨axis F i,by rw [axis_dot]; exact p⟩

theorem Ray.test (u : Ray K S f x) : Hit K S f g ↔ g ⬝ᵥ x ≠ 0 := by
  constructor
  · exact fun t e => u.ne (t x u.rad u.orth e)
  intro e y p a b
  obtain ⟨t,rfl⟩ := u.gen _ p a
  rw [dotProduct_smul,smul_eq_mul] at b
  rw [(mul_eq_zero.mp b).resolve_right e,zero_smul]

theorem Hit.ray (v : Hit K S f g) (k : Flat K S) :
    ∃ x, Ray K S f x ∧ g ⬝ᵥ x ≠ 0 := by
  obtain ⟨x,m,a,b⟩ := k f
  have c : g ⬝ᵥ x ≠ 0 := fun t => b (v x m a t)
  refine ⟨x,⟨m,a,b,?_⟩,c⟩
  intro y p d
  refine ⟨(g ⬝ᵥ y)/(g ⬝ᵥ x),sub_eq_zero.mp (v _ (p.sub (m.smul _)) ?_ ?_)⟩
  · rw [dotProduct_sub,dotProduct_smul,d,a,smul_zero,sub_zero]
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ c,sub_self]

theorem Ray.witness (v : Ray K S f x) (k : Flat K S) :
    ∃ y, Rad K S y ∧ f ⬝ᵥ y ≠ 0 := by
  obtain ⟨g,m⟩ := nz_dot v.ne
  obtain ⟨y,t,a,b⟩ := k g
  exact ⟨y,t,fun d => b (v.test.mpr m _ t d a)⟩

end NR15.Root.Flag
