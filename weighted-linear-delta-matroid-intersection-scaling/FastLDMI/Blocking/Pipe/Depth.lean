import FastLDMI.Blocking.Pipe.Raise

/-! Correctness of every finite depth-first trace, including all reconstruction reservations and charged accesses. -/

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

theorem Walk.valid (r : Good A S L δ.H okay step)
    (p : Walk δ L step b₀ y₀ tag x b₁ y₁ ans R t₀)
    (w : Sound A S L δ b₀) (v : okay y₀) :
    Verdict A S L δ okay b₁ y₁ x ans R := by
  induction p with
  | done z a => exact deliver r w v z a
  | win z p ih => exact raise w z p.persists (ih w v)
  | @loss b c d s t x u v i p R U tr st z l f ih jh =>
    obtain ⟨m,n,_⟩ := scan_some z
    have q := ih w v
    obtain ⟨a,_,k⟩ := returned w m l.persists q
    have e := jh a q.state
    rw [←insert_union]
    exact e.pad (k.trans (f.persists.proof _ a.ready.1)) (q.bound.extend w m n)

theorem Walk.answer (r : Good A S L δ.H okay step)
    (p : Walk δ L step b₀ y₀ tag x b₁ y₁ ans R t₀)
    (w : Sound A S L δ b₀) (v : okay y₀) :
    Answer A S L b₁ δ.anchor x (b₀.val δ.anchor) R ans := by
  rw [←w.anchor p.persists]
  exact (p.valid r w v).correct

end Deck
end Memo
end
end FastLDMI.Blocking.Route.Pipe
