import FastLDMI.Blocking.Pipe.Forward

/-! A stored proxy is legal when its numerical column vanishes on the suffix and its ticket belongs to the same group. -/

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

structure Proxy (b : Memo X I K) (H : Finset I) (a c : X) : Prop where
  slot : a ∈ b.used
  ready : c ∈ b.used
  linked : b.key a = b.key c
  low : Blank H (b.val c)

omit [Fintype I] in
theorem Proxy.mono (p : Proxy b₀ H a₁ a₂) (f : Persists b₀ b₁) :
    Proxy b₁ H a₁ a₂ :=
  ⟨f.sub p.slot,f.sub p.ready,f.group _ p.slot _ p.ready p.linked,
    by rw [(f.value _ p.ready).2];exact p.low⟩

def wrap (b : Memo X I K) (L : Finset I) (a : X) (x : I → K) :
    Option (Plan I K) → Option (Plan I K)
  | some v => some (.put (b.hold a) L x v)
  | none => none

theorem exchange (h : Guide A S L) (g : Valid A S L b₀)
    (n : Names b₀ a₁ x) (v : Names b₀ a₂ z) (e : b₀.key a₁ = b₀.key a₂)
    (p : Won A S L z y R plan) :
    Won A S L x y (b₀.hold a₁ ∪ R) (.put (b₀.hold a₁) L x plan) := by
  obtain ⟨u,d,r,q⟩ := g.known n v e
  rw [union_comm]
  exact p.put h d q (g.line v) r (g.line n) (fun _ _ => rfl)

theorem substitute (h : Guide A S L) (g : Valid A S L b₀)
    (n : Names b₀ a₁ x) (v : Names b₀ a₂ z) (e : b₀.key a₁ = b₀.key a₂)
    (p : Settles A S L b₀ a₂ a₃ z y R ans) :
    Settles A S L b₀ a₁ a₃ x y (b₀.hold a₁ ∪ R) (wrap b₀ L a₁ x ans) := by
  cases ans with
  | none =>
    have j := e.trans p.1
    exact ⟨j,union_subset (by rw [hold,hold,j]) p.2⟩
  | some => exact exchange h g n v e p

theorem Settles.down (p : Settles A S L b₀ a₁ a₂ x y R ans) (m : U ⊆ R) :
    Settles A S L b₀ a₁ a₂ x y U ans := by
  cases ans with
  | none => exact ⟨p.1,m.trans p.2⟩
  | some => exact Won.down p m

end Memo
end
end FastLDMI.Blocking.Route.Pipe
