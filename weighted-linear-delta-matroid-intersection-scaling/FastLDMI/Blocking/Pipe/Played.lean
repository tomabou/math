import FastLDMI.Blocking.Pipe.SecondActual

/-! A replay winner follows the first child only. On failure, the entered second child determines the continuation plan. -/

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

def wonNotice (A : I → I → K) (S L : Finset I) (ψ : I → I)
    (k : I) (p : Notice X I K Y) (π : Plan I K) : Notice X I K Y :=
  ⟨p.next,.win (.add k (.put (fiber (L \ S) ψ k) L (A k) π)),insert k p.paid,p.visits⟩

def Job.cont (j : Job I X K) (A : I → I → K) (L : Finset I) (k : I)
    (W : Finset I) (p q : Notice X I K Y) : Notice X I K Y :=
  let t := revise L W (Lane.residue j.lane.screen (A j.lane.j) k) q.reply
  ⟨q.next,unmask j.right t,insert k (p.paid ∪ q.paid),p.visits + q.visits⟩

theorem Opened.win (u : Ready A S L c okay s₀) (ctx : Context A S L c φ ψ)
    (j : Admitted A S L c φ s₀ j₀)
    (a : Parts A (L \ S) c φ j₀.lane k t₁ t₂)
    (p : Opened A S L c okay φ ψ s₀ j₀ k t₁ p₁)
    (z : Stage s₀ (j₀.load A s₀ k) 1) (e : p₁.reply = .win plan) :
    Verified A S L c okay s₀ j₀.lane.x (A j₀.lane.j) (1 + units t₁)
      (wonNotice A S L ψ k p₁ plan) := by
  have r := p.actual u ctx a
  rw [e] at r
  have b := Report.toVerified p
  exact ⟨b.post,z.chain b.growth,
    j.align.win u.guide ctx.scheme j.lane a.split r (Lane.first_top ctx.scheme a.split b.roof),
    Lane.roof_win ctx.scheme a.split b.roof⟩

theorem Opened.cont (u : Ready A S L c okay s₀) (ctx : Context A S L c φ ψ)
    (j : Admitted A S L c φ s₀ j₀)
    (a : Parts A (L \ S) c φ j₀.lane k t₁ t₂)
    (p : Opened A S L c okay φ ψ s₀ j₀ k t₁ p₁)
    (z : Stage s₀ (j₀.load A s₀ k) 1) (e : p₁.reply = .loss W)
    (q : Issued A S L c okay φ p₁.next (laterJob A S L c φ j₀ k t₁ t₂ W) p₂) :
    Verified A S L c okay s₀ j₀.lane.x (A j₀.lane.j) (1 + units t₁ + units t₂)
      (j₀.cont A L k W p₁ p₂) := by
  obtain ⟨r,f⟩ := p.loss u ctx a e
  have b := Report.toVerified p
  have d := Report.toVerified q
  exact ⟨d.post,(z.chain b.growth).chain d.growth,
    j.align.next u.guide ctx.scheme j.lane a.split a.left.includes r f d.correct,
    Lane.roof_next ctx.scheme a.split (a.contact ctx.scheme) b.roof d.roof⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
