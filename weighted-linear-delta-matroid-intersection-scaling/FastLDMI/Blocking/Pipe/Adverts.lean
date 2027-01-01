import FastLDMI.Blocking.Pipe.Dormant

/-! A maximal prefix proxy among ordinary names names the first position of its initial colour. -/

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

variable {Y : Type} {okay : Y → Prop} {step : Deck.Child X Y I K}
    {y₀ y₁ : Y} {μ ν : List X} {c₀ c₁ c₂ : ℕ}

variable {c : Machine I X} {s₀ s₁ s₂ s₃ : Tape X I K Y}
    {q₀ q₁ : Reply I K} {tr : Lane.Tree I}

variable {p₀ p₁ p₂ : Notice X I K Y}

variable [DecidableEq K] {j₀ j₁ j₂ : Job I X K} {t₀ t₁ t₂ : Lane.Tree I}
variable {q : Argument I X K}

variable {F G E B₀ : Finset X} {m : Y → ℕ} {n₀ n₁ : ℕ}

variable {courier : Courier step} {base : I → I} {δ : Deck I X}
omit [Fintype I]

def Adverts (ord : I → X) (T : Finset I) (F Z : Finset X) (b : Memo X I K)
    (tag : Option X) (x : I → K) :=
  ∀ a, tag = some a → Sent ord T F Z b a x

structure Orderly (T : Finset I) (δ : Deck I X) : Prop where
  anti : StrictAnti δ.ord
  marked : ∀ i ∈ T, δ.ord i ∈ δ.marked ↔ i ∉ δ.H

theorem Orderly.send (l : Orderly (L \ S) δ) (w : Deck.Sound A S L δ b₀)
    (v : Catalog δ.ord δ.root (L \ S) F b₀)
    (m : a₁ ∈ b₀.used) (p : Eligible δ.ord δ.root (L \ S) F a₁) :
    Adverts δ.ord (L \ S) F δ.marked b₀ (find δ.name δ.marked b₀ a₁)
      (b₀.val (select δ.name δ.marked b₀ a₁)) := by
  intro a e
  have z := (picked (d:=δ.name) w.earlier m).2.2
  rw [e] at z
  have h := δ.name.peak_max (δ.marked.filter fun c => b₀.key c = b₀.key a₁)
  unfold find at e
  rw [e] at h
  have q := v _ m p _ (w.earlier _ z.1).1 (mem_filter.mp h.1).2
  refine ⟨z.1,z.2,?_⟩
  intro i n f
  have j := (l.marked i n).mp (f.symm ▸ z.1)
  have r := w.diag.roots _ n
  have g : δ.root i ∉ δ.H := fun t => j (w.diag.final _ t _ n r.2.2)
  have k : b₀.key (δ.ord (δ.root i)) = b₀.key a₁ := by
    rw [←w.names.canonical _ n,f]
    exact (mem_filter.mp h.1).2
  have t := h.2 _ (mem_filter.mpr ⟨(l.marked _ r.1).mpr g,k⟩)
  have s : δ.root i = i := le_antisymm r.2.2
    (l.anti.le_iff_ge.mp (t.trans_eq f.symm))
  simpa only [s,f] using q _ n f

theorem Adverts.mono (p : Public H Z b₀)
    (x₀ : Adverts ord T F Z b₀ tag x) (t : Persists b₀ b₁) :
    Adverts ord T F Z b₁ tag x := by
  intro a n
  obtain ⟨z,v,k⟩ := x₀ _ n
  exact ⟨z,((t.value _ (p _ z).1).2).trans v,k⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
