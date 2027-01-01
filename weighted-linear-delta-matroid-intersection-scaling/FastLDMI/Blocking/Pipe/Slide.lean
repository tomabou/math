import FastLDMI.Blocking.Pipe.Restore
import FastLDMI.Blocking.Pipe.Spent

/-! Changing a target inside a color does not change a single
living row outside the color. Inside the color no row is left live. -/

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


variable {Z : I → I → K}

theorem Dye.slots (a : Dye A S L U p) (o : Tri A) (b : Best A S L P x y)
    (d : Dual A S P x y D) (r : Along (L \ U) p x)
    (l : Live A D S L P i) :
    (∀ k ∈ U, D i k = 0) ∧ ∀ z, Along (L \ U) p z → D i ⬝ᵥ z = 0 := by
  have e := a.exterior b d l (a.consumed o b d r l)
  exact a.span b.1 r (a.anchor o b.2.1) e.1 e.2 (d.left _)

theorem Dye.row (a : Dye A S L U p) (o : Tri A) (b : Best A S L P x y)
    (d : Dual A S P x y D) (r : Along (L \ U) p x)
    (c : Works A S Q z w) (e : Dual A S Q z w Z) (t : Along (L \ U) p z)
    (eq : P \ U = Q \ U) (v : ∀ j ∈ L \ U, y j = w j)
    (l : Live A D S L P i) : D i = Z i := by
  have g := a.slots o b d r l
  have h := a.consumed o b d r l
  apply c.unique
  · intro j n
    rw [e.off i j n]
    by_cases m : j ∈ U
    · rw [g.1 _ m,if_neg (show i ≠ j from fun q => h (q.symm ▸ m))]
    have k : j ∉ P := fun u => n (mem_sdiff.mp
      (show j ∈ Q \ U by rw [←eq];exact mem_sdiff.mpr ⟨u,m⟩)).1
    exact d.off _ _ k
  · intro j n
    rw [e.via _ _ n]
    by_cases m : j ∈ U
    · rw [g.2 _ (a.one j m),if_neg (show i ≠ j from fun q => h (q.symm ▸ m))]
    have k : j ∈ P := (mem_sdiff.mp
      (show j ∈ P \ U by rw [eq];exact mem_sdiff.mpr ⟨(mem_sdiff.mp n).1,m⟩)).1
    exact d.via _ _ (mem_sdiff.mpr ⟨k,(mem_sdiff.mp n).2⟩)
  · rw [g.2 z t,e.left]
  have s : Supp (L \ U) (D i) := by
    intro j u
    by_cases m : j ∈ U
    · exact g.1 j m
    exact l.support b d _ (fun n => u (mem_sdiff.mpr ⟨n,m⟩))
  rw [←support_dot s v,d.right,e.right]

theorem Dye.slide (a : Dye A S L U p) (o : Tri A) (b : Best A S L P x y)
    (d : Dual A S P x y D) (r : Along (L \ U) p x)
    (c : Works A S Q z w) (e : Dual A S Q z w Z) (t : Along (L \ U) p z)
    (eq : P \ U = Q \ U) (v : ∀ j ∈ L \ U, y j = w j)
    (l : Live A D S L P i) : Live A Z S L Q i := by
  have g (k) (m : Live A D S L P k) : k ∉ Q := fun n =>
    m.unused (mem_sdiff.mp (show k ∈ P \ U by
      rw [eq];exact mem_sdiff.mpr ⟨n,a.consumed o b d r m⟩)).1
  induction l with
  | source m s u => exact .source m s (g _ (.source m s u))
  | step h m s u x ih =>
    exact .step ih m s (g _ (.step h m s u x))
      (by rwa [←a.row o b d r c e t eq v h])

end
end FastLDMI.Blocking.Route.Pipe
