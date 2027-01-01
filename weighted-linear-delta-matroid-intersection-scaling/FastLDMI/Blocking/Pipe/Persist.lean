import FastLDMI.Blocking.Pipe.Install

/-! Persistence of tickets under later confirmations. -/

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

variable {φ ψ : I → I}

variable {J : Finset I} {o : Arms.Dag.Order I}

variable {X : Type} {a₁ a₂ a₃ a₄ : X}
namespace Memo

variable {b₀ b₁ b₂ : Memo X I K}
omit [Fintype I]

structure Persists (b c : Memo X I K) : Prop where
  value : ∀ i ∈ b.used, Names c i (b.val i)
  group : ∀ i ∈ b.used, ∀ j ∈ b.used, b.key i = b.key j → c.key i = c.key j
  proof : ∀ i ∈ b.used, b.hold i ⊆ c.hold i

namespace Persists

omit [LinearOrder I] [Field K] in
theorem refl (b : Memo X I K) : Persists b b :=
  ⟨fun _ v => ⟨v,rfl⟩,fun _ _ _ _ e => e,fun _ _ => Subset.rfl⟩

omit [LinearOrder I] [Field K] in
theorem names (p : Persists b₀ b₁) (q : Names b₀ a₁ x) :
    Names b₁ a₁ x := by
  rw [←q.2]
  exact p.value _ q.1

omit [LinearOrder I] [Field K] in
theorem carries (p : Persists b₀ b₁) (q : Carries b₀ a₁ U) :
    Carries b₁ a₁ U :=
  ⟨(p.value _ q.1).1,q.2.trans (p.proof _ q.1)⟩

omit [LinearOrder I] [Field K] in
theorem sub (p : Persists b₀ b₁) : b₀.used ⊆ b₁.used :=
  fun _ v => (p.value _ v).1

theorem chain (p : Persists b₀ b₁) (q : Persists b₁ b₂) : Persists b₀ b₂ :=
  ⟨fun _ v => q.names (p.value _ v),
    fun _ m _ n e => q.group _ (p.sub m) _ (p.sub n) (p.group _ m _ n e),
    fun _ m => (p.proof _ m).trans (q.proof _ (p.sub m))⟩

variable [DecidableEq X]

theorem link : Persists b₀ (b₀.link a₁ a₂ U) :=
  ⟨fun _ v => ⟨v,rfl⟩,fun _ _ _ _ e => by simp only [Memo.link,e],fun _ _ => belongs⟩

theorem add (g : Valid A S L b₀) (f : a₁ ∉ b₀.used) :
    Persists b₀ (b₀.add a₁ x) := by
  refine ⟨fun _ v => ⟨mem_insert_of_mem v,(old g f v).1⟩,?_,
    fun _ v => subset_of_eq (old g f v).2.2.symm⟩
  intro i m j n e
  rw [(old g f m).2.1,(old g f n).2.1,e]

end Persists

end Memo
end
end FastLDMI.Blocking.Route.Pipe
