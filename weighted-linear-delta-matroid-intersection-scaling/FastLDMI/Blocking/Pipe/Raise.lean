import FastLDMI.Blocking.Pipe.Verdict

/-! Raise a successful ordinary comparison through the row whose scan requested it. -/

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

variable {Y : Type} {y₀ y₁ y₂ : Y} {okay : Y → Prop} {reply : Reply I K}

variable {step : Child X Y I K} [DecidableEq K]
    {t₀ t₁ t₂ : Lane.Tree I}

theorem raise (w : Sound A S L δ b₀) (z : δ.scan b₀ x = some i)
    (u : Persists b₀ b₁)
    (v : Verdict A S L δ okay b₁ y₁ (δ.value b₀ i) (some plan) R) :
    Verdict A S L δ okay b₁ y₁ x (some (δ.lift L i b₁ plan)) (insert i R) := by
  obtain ⟨m,f,_⟩ := scan_some z
  have b := v.sound
  have a := b.names.ordinary _ (w.diag.later m)
  have c := u.names (w.choice m).1
  have t := exchange w.live b.valid a c (w.old m u) v.correct
  have l := (w.cleared z).mono (u.proof _ w.ready.1)
  have n := advance w.live w.diag b.valid b.ready m f b.blank l
    (t.down subset_union_right) (v.bound.2 i m (w.before m))
  refine ⟨b,v.state,?_,v.bound.extend w m f⟩
  rw [lift,a.2]
  exact n.down subset_union_right

omit [DecidableEq K] in
theorem returned (w : Sound A S L δ b₀) (m : i ∈ δ.H)
    (p : Persists b₀ b₁)
    (v : Verdict A S L δ okay b₁ y₁ (δ.value b₀ i) none R) :
    Sound A S L δ (δ.resume i b₀ b₁) ∧
    (δ.resume i b₀ b₁).key (δ.ord i) = (δ.resume i b₀ b₁).key δ.anchor ∧
    insert i R ⊆ (δ.resume i b₀ b₁).hold δ.anchor := by
  have c := v.sound
  have u := p.names (w.choice m).1
  obtain ⟨g,r⟩ := v.correct.pass u c.ready w.live c.valid
  have q := c.mono Persists.link g
  have e := (w.old m (p.chain (Persists.link (a₁:=δ.which b₀ i)
    (a₂:=δ.anchor) (U:=b₁.hold δ.anchor)))).trans r.1
  exact ⟨q,e,insert_subset (q.names.loaded (w.diag.later m) e) r.2⟩

end Deck
end Memo
end
end FastLDMI.Blocking.Route.Pipe
