import FastLDMI.Blocking.Pipe.Select

/-! Search the suffix for the latest contacting row whose ordinary name has not been joined to the anchor. Only a genuinely unsettled row invokes a recursive scan. -/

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

variable [LinearOrder X] {d : Arms.Dag.Order X} {e : X} {Z : Finset X}
    {tag : Option X}

namespace Deck
variable {δ : Deck I X}
omit [Fintype I]
variable [DecidableEq K]

def missing (δ : Deck I X) (b : Memo X I K) (x : I → K) : Finset I :=
  δ.H.filter (fun i => x i ≠ 0 ∧ b.key (δ.ord i) ≠ b.key δ.anchor)

def scan (δ : Deck I X) (b : Memo X I K) (x : I → K) :=
  δ.row.peak (δ.missing b x)

theorem unmet : i ∈ δ.missing b₀ x ↔
    i ∈ δ.H ∧ x i ≠ 0 ∧ b₀.key (δ.ord i) ≠ b₀.key δ.anchor := mem_filter

theorem scan_none (v : δ.scan b₀ x = none) : δ.missing b₀ x = ∅ := by
  have z := δ.row.peak_max (δ.missing b₀ x)
  unfold scan at v
  rw [v] at z
  exact z

theorem scan_some (v : δ.scan b₀ x = some i) :
    i ∈ δ.H ∧ x i ≠ 0 ∧ b₀.key (δ.ord i) ≠ b₀.key δ.anchor ∧
    ∀ j ∈ δ.missing b₀ x, j ≤ i := by
  have z := δ.row.peak_max (δ.missing b₀ x)
  unfold scan at v
  rw [v] at z
  obtain ⟨r,s,t⟩ := unmet.mp z.1
  exact ⟨r,s,t,z.2⟩

theorem Sound.done (w : Sound A S L δ b₀) (v : δ.scan b₀ x = none) :
    Cleared δ.H x (b₀.hold δ.anchor) := by
  intro j m n
  apply w.names.loaded (w.diag.later m)
  by_contra e
  have q : j ∈ δ.missing b₀ x := unmet.mpr ⟨m,n,e⟩
  rw [scan_none v] at q
  exact notMem_empty _ q

theorem Sound.cleared (w : Sound A S L δ b₀) (v : δ.scan b₀ x = some i) :
    Cleared (above δ.H i) x (b₀.hold δ.anchor) := by
  intro j m n
  obtain ⟨r,l⟩ := mem_filter.mp m
  apply w.names.loaded (w.diag.later r)
  exact by_contra fun z => l.not_ge ((scan_some v).2.2.2 _ (unmet.mpr ⟨r,n,z⟩))

end Deck
end Memo
end
end FastLDMI.Blocking.Route.Pipe
