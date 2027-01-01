import FastLDMI.Blocking.Pipe.RootRoof

/-! Restoring root replies with one deferred reservation for the second case. -/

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

def Argument.cont (q : Argument I X K) (L : Finset I) (k : I)
    (W : Finset I) (p v : Notice X I K Y) : Notice X I K Y :=
  ⟨v.next,revise L W (Lane.residue q.x q.y k) v.reply,
    insert k (p.paid ∪ v.paid),p.visits + v.visits⟩

theorem Initial.win (u : Ready A S L c okay s₀) (ctx : Context A S L c φ ψ)
    (v : Division A (L \ S) c φ q k t₁ t₂)
    (p : Initial A S L c okay φ ψ s₀ q e μ k t₁ p₁)
    (z : Stage s₀ (q.load s₀ e μ k) 1) (f : p₁.reply = .win plan) :
    Verified A S L c okay s₀ q.x q.y (1 + units t₁) (wonNotice A S L ψ k p₁ plan) := by
  have r := p.actual u ctx v
  rw [f] at r
  have b := Report.toVerified p
  have y := Lane.start_top ctx.scheme v.split b.roof
  exact ⟨b.post,z.chain b.growth,(Lane.joins u.guide ctx.scheme v.split).success u.guide r y,
    root_ceiling ctx.scheme v.split b.roof⟩

theorem Initial.cont (u : Ready A S L c okay s₀) (ctx : Context A S L c φ ψ)
    (v : Division A (L \ S) c φ q k t₁ t₂)
    (p : Initial A S L c okay φ ψ s₀ q e μ k t₁ p₁)
    (z : Stage s₀ (q.load s₀ e μ k) 1) (f : p₁.reply = .loss W)
    (s : Issued A S L c okay φ p₁.next (q.second (L \ S) φ k t₁ t₂ W) p₂) :
    Verified A S L c okay s₀ q.x q.y (1 + units t₁ + units t₂) (q.cont L k W p₁ p₂) := by
  obtain ⟨r,b⟩ := p.loss u ctx v f
  have a := Report.toVerified p
  have d := Report.toVerified s
  have n := v.contact ctx.scheme
  have h := Lane.joins u.guide ctx.scheme v.split
  exact ⟨d.post,(z.chain a.growth).chain d.growth,
    h.resume u.guide r (b n) (b (at_pin n)) d.correct.swap (fun _ _ => rfl),
    root_later ctx.scheme v.split a.roof n d.roof⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
