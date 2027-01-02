import NR15.Root.Indexed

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

namespace M1
open DNS DNS.Spine
variable {J : Type} [Fintype J] [DecidableEq J] {l : J → J} {E : J ≃ I}
    {A B : Finset J} {u v : J → F}

def Align (E : J ≃ I) (h : I → I) (l : J → J) :=
  ∀ j, E (l j) = h (E j)
theorem dot_comp (E : J ≃ I) (f g : I → F) :
    (f ∘ E) ⬝ᵥ (g ∘ E) = f ⬝ᵥ g := E.sum_comp (fun i => f i*g i)

theorem comp_axis (E : J ≃ I) (j : J) : axis F j ∘ E.symm = axis F (E j) := by
  ext i
  obtain ⟨j,rfl⟩ := E.surjective i
  simp [axis,Pi.single_apply]

theorem mem_rename {j : J} : E j ∈ A.image E ↔ j ∈ A := by simp
theorem image_every (E : J ≃ I) : (univ.image E) = univ := by
  ext i; simp [E.surjective i]

theorem on_rename (E : J ≃ I) : On A (x ∘ E) ↔ On (A.image E) x := by
  constructor
  · intro v i m
    obtain ⟨j,rfl⟩ := E.surjective i
    exact v j (mt mem_rename.mpr m)
  intro v j y
  exact v (E j) (mt mem_rename.mp y)

theorem rad_rename (E : J ≃ I) :
    Rad (K.submatrix E E) A (x ∘ E) ↔ Rad K (A.image E) x := by
  rw [Rad,on_rename,Rad]
  apply and_congr_right
  intro _
  have q (j : J) :
      ((K.submatrix E E) *ᵥ (x ∘ E)) j = (K *ᵥ x) (E j) := dot_comp E (K (E j)) x
  constructor
  · intro v i m
    obtain ⟨j,r,rfl⟩ := mem_image.mp m
    rw [← q]; exact v _ r
  intro v j m
  rw [q]; exact v _ (mem_rename.mpr m)

theorem hit_rename (E : J ≃ I) :
    Hit (K.submatrix E E) A (f ∘ E) (g ∘ E) ↔ Hit K (A.image E) f g := by
  constructor
  · intro t x r m n
    have q := t (x ∘ E) ((rad_rename E).mpr r)
      ((dot_comp ..).trans m) ((dot_comp ..).trans n)
    funext i
    obtain ⟨j,rfl⟩ := E.surjective i
    exact congrFun q j
  intro t u b m n
  let x := u ∘ E.symm
  have h : u = x ∘ E := by ext i; simp [x]
  rw [h,rad_rename] at b
  rw [h,dot_comp] at m n
  rw [h,t _ b m n]
  rfl

theorem Align.closed (a : Align E h l) (t : AllOrNone l A) :
    AllOrNone h (A.image E) := by
  intro i m j q
  obtain ⟨z,u,rfl⟩ := mem_image.mp m
  obtain ⟨v,rfl⟩ := E.surjective j
  exact mem_rename.mpr (t _ u _ (E.injective (by rw [a,a,q])))

theorem Align.choice (a : Align E h l) (t : Path.Choice l id A) :
    Path.Choice h id (A.image E) := by
  intro i m
  obtain ⟨z,u,rfl⟩ := mem_image.mp m
  obtain ⟨v,w,y,b⟩ := t _ u
  refine ⟨E v,by rw [← a,← a,w],fun r => y (E.injective (r.trans (a z).symm)),?_⟩
  intro j q
  obtain ⟨l',rfl⟩ := E.surjective j
  rw [mem_rename,b _ (E.injective (by rw [a,a,q])),← a]
  simp

theorem Align.stars (a : Align E h l) (s : Stars K h) :
    Stars (K.submatrix E E) l := by
  refine ⟨s.form.pull _,fun i => E.injective (by rw [a,a,s.idem]),?_,?_,?_⟩
  · intro j
    obtain ⟨i,t,u⟩ := s.arms (E j)
    obtain ⟨k,rfl⟩ := E.surjective i
    exact ⟨k,E.injective (by rw [a,a,t]),fun m => u ((congrArg E m).trans (a _))⟩
  · exact fun i j t => s.inside _ _ (by rw [← a,← a,t])
  intro A q n v
  apply s.fresh _ (a.choice q) (n.image _)
  intro y m b
  have e := (rad_rename E).mpr (show Rad K (A.image E) y from ⟨m,b⟩)
  have u := v _ e.1 e.2
  funext i
  obtain ⟨j,rfl⟩ := E.surjective i
  exact congrFun u j

end M1
end NR15.Root.Flag
