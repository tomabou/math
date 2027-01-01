import FastLDMI.Blocking.Pipe.Unpack

/-! Allocate the single temporary residual in a root fork. Its active endpoint is reserved for the second child. -/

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

def Argument.load (q : Argument I X K) (s : Tape X I K Y) (e : X) (μ : List X)
    (k : I) := s.write e μ (Lane.residue q.x q.y k) false

def Argument.first (q : Argument I X K) (T : Finset I) (φ ψ : I → I)
    (e : X) (k : I) (t : Lane.Tree I) : Job I X K :=
  ⟨Lane.start T φ q.x q.y k,e,∅,fiber T ψ k,t⟩

def Argument.second (q : Argument I X K) (T : Finset I) (φ : I → I)
    (k : I) (t₁ t₂ : Lane.Tree I) (W : Finset I) : Job I X K :=
  ⟨Lane.follow (q.firstSet T φ k t₁) q.x q.y k,if q.y k = 0 then q.a else q.b,∅,W,t₂⟩

def Initial (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (okay : Y → Prop) (φ ψ : I → I) (s : Tape X I K Y) (q : Argument I X K)
    (e : X) (μ : List X) (k : I) (t : Lane.Tree I) (p : Notice X I K Y) :=
  Issued A S L c okay φ (q.load s e μ k) (q.first (L \ S) φ ψ e k t) p

theorem Division.open (u : Ready A S L c okay s₀)
    (ctx : Context A S L c φ ψ) (v : Division A (L \ S) c φ q k t₁ t₂)
    (n : s₀.spare = e :: μ) :
    Ready A S L c okay (q.load s₀ e μ k) ∧ Stage s₀ (q.load s₀ e μ k) 1 ∧
    Admitted A S L c φ (q.load s₀ e μ k) (q.first (L \ S) φ ψ e k t₁) := by
  have h := (Lane.joins u.guide ctx.scheme v.split).tail
  obtain ⟨l,w⟩ := u.write (flag:=false) n h (by simp)
  exact ⟨l,w,Lane.Valid.start ctx.scheme v.split.last.1,new_name,
    Lane.start_align u.guide ctx.scheme ctx.truth ctx.shadow
      (ctx.scheme.later v.split.last.1) h,v.left⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
