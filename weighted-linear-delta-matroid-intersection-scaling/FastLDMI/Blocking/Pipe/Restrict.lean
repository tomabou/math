import FastLDMI.Blocking.Pipe.Prefix

/-! Surviving rows and failed requests inside a predecessor-closed
set can be certified on the smaller set. -/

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


namespace Prefix

theorem outside (m : Prefix A S L H)
    (x₀ : Blank (L \ H) x) (y₀ : Blank (L \ H) y)
    (b : Best A S H P x y) (d : Dual A S P x y D)
    (v : i ∈ L) (g : i ∉ H) : D i = Star.unitVec K i := by
  have u := mem_sdiff.mpr ⟨v,g⟩
  apply b.2.1.unique
  · intro j n
    rw [d.off _ _ n]
    simp [Star.unitVec,Pi.single_apply,eq_comm]
  · intro j n
    have p := sdiff_subset_sdiff b.1 Subset.rfl n
    have q : i ≠ j := fun e => g (e.symm ▸ (mem_sdiff.mp p).1)
    rw [d.via _ _ n,if_neg q,Star.unit_dot,m.cut _ p _ u]
  · rw [d.left,Star.unit_dot,x₀ _ u]
  rw [d.right,Star.unit_dot,y₀ _ u]

theorem restrict (m : Prefix A S L H)
    (x₀ : Blank (L \ H) x) (y₀ : Blank (L \ H) y)
    (b : Best A S H P x y) (d : Dual A S P x y D)
    (v : Live A D S L P i) (g : i ∈ H) : Live A D S H P i := by
  induction v with
  | source _ q r => exact .source g q r
  | @step j k h _ n p u ih =>
    apply Live.step (ih _) g n p u
    by_contra e
    rw [m.outside x₀ y₀ b d h.mem e,Star.unit_dot,
      m.cut _ (mem_sdiff.mpr ⟨g,n⟩) _ (mem_sdiff.mpr ⟨h.mem,e⟩)] at u
    exact u rfl

theorem prize (m : Prefix A S L H) (o : Tri A)
    (x₀ : Blank (L \ H) x) (y₀ : Blank (L \ H) y)
    (b : Prize A S H x y P R) (u : R ⊆ H) :
    Prize A S L x y P R :=
  ⟨m.best o x₀ y₀ b.best,fun _ d _ n v =>
    b.dead _ d _ n (m.restrict x₀ y₀ b.best d v (u n))⟩

theorem closed (m : Prefix A S L H) (o : Tri A)
    (x₀ : Blank (L \ H) x) (y₀ : Blank (L \ H) y)
    (b : Closed A S H x y) : Closed A S L x y :=
  fun _ l r => b _ (m.support o x₀ y₀ l r) r

end Prefix

end
end FastLDMI.Blocking.Route.Pipe
