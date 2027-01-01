import FastLDMI.Blocking.Pipe.Transmit

/-! Persistent colors and consumption of a target from a color. -/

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


theorem Dye.spent (a : Dye A S L U p) (b : Best A S L P x y)
    (d : Dual A S P x y D) (r : Along (L \ U) p z)
    (e : Complete (chart L U P) (P ∩ U) z A)
    (silent : ∀ i, Live A D S L P i → D i ⬝ᵥ z = 0)
    (l : Live A D S L P j) : j ∉ U := by
  induction l with
  | source _ s _ => exact fun u => (mem_sdiff.mp (a.sub u)).2 s
  | @step i j v _ _ _ u ih =>
    intro t
    have g := a.exterior b d v ih
    exact u ((a.span b.1 r e g.1 g.2 (silent i v)).2 _ (a.one _ t))

theorem Dye.consumed (a : Dye A S L U p) (o : Tri A) (b : Best A S L P x y)
    (d : Dual A S P x y D) (r : Along (L \ U) p x)
    (l : Live A D S L P j) : j ∉ U :=
  a.spent b d r (a.anchor o b.2.1) (fun _ _ => d.left _) l

structure Evolve (A B D : I → I → K) (S L P T R : Finset I) : Prop where
  new : Guide B T R
  type : ∀ j ∈ L \ S, j ∉ T
  lives : ∀ j ∈ R, j ∈ L → Live A D S L P j
  update : ∀ j ∈ R, ∀ i ∈ R, i ∈ L \ S →
    B i j = if j ∈ L then D j ⬝ᵥ A i else 0

theorem Dye.remains (a : Dye A S L U p) (o : Tri A) (b : Best A S L P x y)
    (d : Dual A S P x y D) (t : Evolve A B D S L P T R)
    (e : (U ∩ R).Nonempty) :
    ∃ i ∈ U ∩ R, Dye B T R (U ∩ R) (B i) := by
  have z : U ∩ R ⊆ R \ T := fun i m =>
    mem_sdiff.mpr ⟨(mem_inter.mp m).2,t.type _ (a.sub (mem_inter.mp m).1)⟩
  obtain ⟨i,y,w⟩ := t.new.earlier z e
  have y₀ := mem_inter.mp y
  refine ⟨i,y,z,w,?_⟩
  obtain ⟨j,u,k⟩ := w
  obtain ⟨u,v⟩ := mem_sdiff.mp u
  rw [t.update _ u _ y₀.2 (a.sub y₀.1)] at k
  have r : j ∈ L := by_contra fun n => k (if_neg n)
  rw [if_pos r] at k
  have f := a.exterior b d (t.lives j u r) (fun q => v (mem_inter.mpr ⟨q,u⟩))
  intro g h
  obtain ⟨m,n⟩ := mem_inter.mp h
  refine ⟨D j ⬝ᵥ A g / (D j ⬝ᵥ A i),?_⟩
  intro q l
  obtain ⟨l,p⟩ := mem_sdiff.mp l
  rw [t.update _ l _ n (a.sub m),t.update _ l _ y₀.2 (a.sub y₀.1)]
  by_cases h : q ∈ L
  · rw [if_pos h,if_pos h]
    exact a.transmit o b f k (a.one i y₀.1)
      (a.exterior b d (t.lives _ l h) (fun v => p (mem_inter.mpr ⟨v,l⟩))) (a.one _ m)
  simp [h]

end
end FastLDMI.Blocking.Route.Pipe
