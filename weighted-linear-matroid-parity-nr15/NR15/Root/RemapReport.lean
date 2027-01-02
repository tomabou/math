import NR15.Root.ReorderParts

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

variable {Y : Report F} {e : I → ℕ}

theorem remap_spells {b : Section J F} {t : Label F} (p : Spells (e ∘ E) b t) :
    Spells e (remap E b) t := by
  cases b with
  | first A j c =>
    refine ⟨by rw [image_image]; exact p.1,p.2.1,p.2.2.1,?_⟩
    intro i m
    obtain ⟨k,n,rfl⟩ := mem_image.mp m
    simpa using p.2.2.2 _ n
  | second A j => exact ⟨by rw [image_image]; exact p.1,p.2⟩

theorem Align.report (a : Align E h l) (p : Reports (K.submatrix E E) l (e ∘ E) (f ∘ E) Y) :
    Reports K h e f Y := by
  obtain ⟨L,T,x,y,z⟩ := p
  have v := a.reached x
  rw [image_every] at v
  refine ⟨_,_,v,⟨by rw [List.length_map]; exact y.1,?_⟩,by rw [image_image]; exact z⟩
  intro k m
  rw [List.getElem_map]
  exact remap_spells (y.2 k (by simpa using m))

theorem reindex {q : Stack} (p : Stack.Lists q (names e)) (a : Function.Injective e) :
    ∃ E : Fin q.1 ≃ I, place (numbered q) = e ∘ E := by
  have b (j : Fin q.1) : ∃ i, e i = q.2 j := by
    obtain ⟨i,_,r⟩ := mem_image.mp (p.get j.isLt)
    exact ⟨i,r⟩
  choose t c using b
  have d : Function.Bijective t := by
    constructor
    · intro k m r
      exact Fin.ext (p.inj (mem_range.mpr k.isLt) (mem_range.mpr m.isLt)
        (by rw [← c,← c,r]))
    intro i
    obtain ⟨k,m,x⟩ := p.exists (named e i)
    exact ⟨⟨k,m⟩,a ((c _).trans x)⟩
  exact ⟨Equiv.ofBijective t d,funext fun j => (c j).symm⟩

end M1
end NR15.Root.Flag
