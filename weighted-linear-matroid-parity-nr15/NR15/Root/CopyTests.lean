import NR15.Root.Bridge

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


variable {ρ : I → ℕ}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}

theorem test_equiv {J : Type} [Fintype J] (e : J ≃ I) :
    Test (K.submatrix e e) (f ∘ e) (g ∘ e) r ↔ Test K f g r := by
  classical
  let b := Equiv.optionCongr (Equiv.optionCongr e)
  let A := border (border K f) (cons r g)
  have c : border (border (K.submatrix e e) (f ∘ e)) (cons r (g ∘ e)) =
      A.submatrix b b := by ext (_|_|_) (_|_|_) <;> rfl
  rw [Test,c,Test,regular_iff,regular_iff,isUnit_iff_isUnit_det,isUnit_iff_isUnit_det,
    det_submatrix_equiv_self]

theorem via {J : Type} [Fintype J] {k : J → I}
    (b : Function.Injective k) (m : S = univ.image k)
    (t : Flat K S) (u : Alt K) :
    Hit K S f g ↔ Test (K.submatrix k k) (f ∘ k) (g ∘ k) r := by
  let e : J ≃ S := Equiv.ofBijective (fun j : J => (⟨k j,m.symm ▸
      mem_image_of_mem k (mem_univ j)⟩ : S)) (by
    refine ⟨fun i j q => b (congrArg Subtype.val q),?_⟩
    intro i
    obtain ⟨j,_,e⟩ := mem_image.mp (m ▸ i.property : i.val ∈ univ.image k)
    exact ⟨j,Subtype.ext e⟩)
  rw [hit_iff (r:=r) t u]
  exact (test_equiv e).symm

open DNS.Spine NR53.Skew.Hubs
variable {s₀ : Stars K h} {z₀ : Finset (Arm h)}

theorem port_legal (s : Stars K h) (v : (hubs s c).success g z₀) :
    Live h univ (univ.image ((hubs s c).port z₀)) ∧
    Hit K (univ.image ((hubs s c).port z₀)) c g := by
  let p := hubs s c
  let k := p.port z₀
  have a : Function.Injective k := Path.success_injective (R:=p) (c:=c) v
  have u := Path.choices_of_ports (R:=p) a
  have q : Path.Choice h id (univ.image k) := by
    intro i m
    obtain ⟨j,t,z,b⟩ := u i m
    exact ⟨j,congrArg Subtype.val t,z,fun l d => b l (Subtype.ext d)⟩
  have n : (univ.image k).Nonempty := by
    by_contra e
    apply Path.choice_singular (s.neutral c) (c:=c) v
    intro y _
    exact funext fun j => (e ⟨_,mem_image_of_mem k (mem_univ j)⟩).elim
  exact ⟨⟨subset_univ _,q,n⟩,(via a rfl (flat_choice s q n) s.form (r:=0)).mpr v⟩

theorem in_space (s : Stars K h) (v : x ∈ (hubs s c).W univ c) :
    x ∈ Space K h univ c := by
  intro g l
  apply v
  intro T _ f
  obtain ⟨u,t⟩ := port_legal (c:=c) (g:=g) (z₀:=T) s f
  exact l _ u t

end NR15.Root.Flag
