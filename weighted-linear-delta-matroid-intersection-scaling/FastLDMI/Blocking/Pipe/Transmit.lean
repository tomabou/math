import FastLDMI.Blocking.Pipe.Channels

/-! The post-pivot rank constraints on a dye.  Every surviving
outside position acts by a scalar on its remaining columns. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}

open Arms Arms.Restore


omit [Fintype I] in
theorem Dye.via (a : Dye A S L U p) : P ∩ U ⊆ P \ S := by
  intro i m
  exact mem_sdiff.mpr ⟨(mem_inter.mp m).1,(mem_sdiff.mp (a.sub (mem_inter.mp m).2)).2⟩

omit [Fintype I] in
theorem chart.from (t : Supp P w) : Supp (chart L U P) w :=
  t.mono subset_union_right

omit [Fintype I] in
theorem chart.outside (t : Supp L w) (a : i ∉ U) (b : ∀ j ∉ P, w j = if i=j then 1 else 0) :
    Supp (chart L U P) w := by
  intro j m
  by_cases n : j ∈ L
  · have v : i ≠ j := fun z => m (mem_union_left _ (mem_sdiff.mpr ⟨n,z ▸ a⟩))
    rw [b _ (fun k => m (mem_union_right _ k)),if_neg v]
  exact t _ n

def Exterior (A : I → I → K) (L U P : Finset I) (w : I → K) :=
  Supp (chart L U P) w ∧ ∀ i ∈ P ∩ U, w ⬝ᵥ A i = 0

theorem Dye.exterior (a : Dye A S L U p) (b : Best A S L P x y)
    (d : Dual A S P x y D) (l : Live A D S L P i) (m : i ∉ U) :
    Exterior A L U P (D i) := by
  refine ⟨chart.outside (l.support b d) m (d.off i),?_⟩
  intro j g
  rw [d.via _ _ (a.via g),if_neg (show i ≠ j from fun e => m (e.symm ▸ (mem_inter.mp g).2))]

theorem Dye.anchor (a : Dye A S L U p) (o : Tri A) (b : Works A S P x y) :
    Complete (chart L U P) (P ∩ U) x A := by
  intro f z
  obtain ⟨w,h,k,q,_⟩ := b.solve o f z 0
  exact ⟨w,chart.from h,fun _ m => k _ (a.via m),q⟩

theorem Dye.extra (a : Dye A S L U p) (o : Tri A) (b : Works A S P x y)
    (s : Exterior A L U P u) (v : u ⬝ᵥ z ≠ 0) :
    Complete (chart L U P) (P ∩ U) z A := by
  intro f r
  obtain ⟨w,h,k,_⟩ := a.anchor o b f 0
  let c := (r-w ⬝ᵥ z) / (u ⬝ᵥ z)
  refine ⟨w+c • u,?_,?_,?_⟩
  · intro i n;simp [h i n,s.1 i n]
  · intro i m
    rw [add_dotProduct,k _ m,smul_dotProduct,s.2 _ m,smul_zero,add_zero]
  rw [add_dotProduct,smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ v,add_sub_cancel]

theorem Dye.transmit (a : Dye A S L U p) (o : Tri A) (b : Best A S L P x y)
    (s : Exterior A L U P u) (v : u ⬝ᵥ z ≠ 0)
    (r : Along (L \ U) p z)
    (t : Exterior A L U P w) (m : Along (L \ U) p f) :
    w ⬝ᵥ f = (u ⬝ᵥ f / (u ⬝ᵥ z)) * w ⬝ᵥ z := by
  let c := (w ⬝ᵥ z) / (u ⬝ᵥ z)
  have h := a.span b.1 r (a.extra o b.2.1 s v)
    (w:=w-c • u) (fun j n => by simp [s.1 j n,t.1 j n])
    (fun j n => by rw [sub_dotProduct,smul_dotProduct,s.2 _ n,t.2 _ n,smul_zero,sub_zero])
    (by rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ v,sub_self])
  have e := h.2 f m
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,sub_eq_zero] at e
  rw [e]
  unfold c
  ring

end
end FastLDMI.Blocking.Route.Pipe
