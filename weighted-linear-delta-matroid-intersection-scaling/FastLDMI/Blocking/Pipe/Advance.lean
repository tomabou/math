import FastLDMI.Blocking.Pipe.Clear

/-! A successful DFS child accounts for its pivot and the previously cleared names. Failed children can be folded into the current group. -/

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

variable {ord : I → X} {plan : Plan I K} {ans : Option (Plan I K)}

theorem advance (h : Guide A S L) (g : Scheme (L \ S) H φ A)
    (l : Valid A S L b₀) (n : Names b₀ a₁ y)
    (m : i ∈ H) (f : x i ≠ 0) (b : Blank H y)
    (c : Cleared (above H i) x (b₀.hold a₁))
    (w : Won A S L (A i) y R plan) (t : Arms.Dag.Top R i) :
    Won A S L x y (b₀.hold a₁ ∪ insert i R) (.add i plan) :=
  won h l n (w.pick h (active h g m f b) t) c.restore

omit [Fintype I] in
theorem earlier (h : Guide A S L) (g : Scheme (L \ S) H φ A) :
    Prefix A S L (L \ H) := by
  refine ⟨sdiff_subset,fun i m => mem_sdiff.mpr
    ⟨h.subset m,fun z => (mem_sdiff.mp (g.later z)).2 m⟩,?_⟩
  intro i m j n
  obtain ⟨l,v⟩ := mem_sdiff.mp m
  obtain ⟨k,z⟩ := mem_sdiff.mp n
  have r : j ∈ H := by_contra (fun u => z (mem_sdiff.mpr ⟨k,u⟩))
  exact g.suffix _ (mem_sdiff.mpr ⟨(mem_sdiff.mp l).1,v⟩) (mem_sdiff.mp l).2 _ r

theorem finish [DecidableEq X] {r : Reply I K} (h : Guide A S L)
    (g : Scheme (L \ S) H φ A)
    (l : Valid A S L b₀) (n : Names b₀ a₁ y) (b : Blank H y)
    (c : Cleared H x (b₀.hold a₁))
    (p : Correct A S (L \ H) (erase H x) y R r) (v : R ⊆ L \ H) :
    Valid A S L (commit b₀ a₁ r) ∧
    Answer A S L (commit b₀ a₁ r) a₁ x y (b₀.hold a₁ ∪ R) (planOf r) := by
  have t : L \ (L \ H) ⊆ H := by
    intro i m
    obtain ⟨u,z⟩ := mem_sdiff.mp m
    exact by_contra (fun a => z (mem_sdiff.mpr ⟨u,a⟩))
  exact forward h l n (p.lower h (earlier h g)
    (fun i m => if_pos (t m)) (fun i m => b i (t m)) v) c.restore

end Memo
end
end FastLDMI.Blocking.Route.Pipe
