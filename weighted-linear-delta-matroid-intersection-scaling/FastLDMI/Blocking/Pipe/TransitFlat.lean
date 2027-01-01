import FastLDMI.Blocking.Pipe.TransitRelay

/-! The anchor of a new rank-one comparison is its fresh residual, never an additional ordinary input. -/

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

theorem Prepare.transit (g : Deck.Good A S L c.H okay step)
    (u : Ready A S L c okay s₀) (h : Access c (L \ S) F)
    (t : Prepare c L step s₀ a₁ a₂ s₁ ans R tr)
    (s : Reportable c (L \ S) F s₀ courier)
    (l : Names s₀.book a₁ x) (n : Names s₀.book a₂ y)
    (a : Eligible c.ord c.base (L \ S) F a₁)
    (b : Eligible c.ord c.base (L \ S) F a₂)
    (f : Flat c.H x y) (q : First c.row c.H x y)
    (r : ∀ i ∈ R, i ∈ c.H → c.ord (c.base i) ∈ F) :
    Transit c (L \ S) F courier s₀ s₁ (tr.splits + 1) := by
  cases t with
  | stop => exact ⟨s.attach u.known l.1 n.1 a b,Nat.le_add_right ..⟩
  | @lift e μ d _ _ _ z p w =>
    obtain ⟨v,m,x₀,e₀⟩ := u.load l n f q z p
    have k := s.load (μ:=μ) u (u.spare p) n.1 b (by
      rw [Machine.delta_eq l n]
      exact slope_ok f q)
    have y := w.transit g v h k x₀ (m.progress.sub l.1) a (Eligible.fresh u (u.spare p))
      (fun _ t f => (u.spare p (f ▸ (u.tracks.ordinary _ t).1)).elim)
      (fun _ e => by contradiction) r
    have l₀ := Machine.loaded (c:=c) (s₀:=s₀) (a₁:=a₁) (a₂:=a₂) (e:=e) (μ:=μ)
    have j := y.calls
    rw [l₀.2] at j
    have o := w.valid g v x₀ (m.names l) e₀
    have h := m.progress.chain o.growth.progress
    cases ans
    · exact ⟨y.final.attach o.post.known (h.sub l.1) (h.sub n.1) a b,j⟩
    exact ⟨y.final,j⟩

theorem FlatRun.transit (g : Deck.Good A S L c.H okay step)
    (u : Ready A S L c okay s₀) (h : Access c (L \ S) F)
    (t : FlatRun c L step s₀ a₁ a₂ s₁ ans R tr)
    (s : Reportable c (L \ S) F s₀ courier)
    (l : Names s₀.book a₁ x) (n : Names s₀.book a₂ y)
    (a : Eligible c.ord c.base (L \ S) F a₁)
    (b : Eligible c.ord c.base (L \ S) F a₂)
    (f : Flat c.H x y)
    (r : ∀ i ∈ R, i ∈ c.H → c.ord (c.base i) ∈ F) :
    Transit c (L \ S) F courier s₀ s₁ (tr.splits + 1) := by
  unfold FlatRun at t
  rw [l.2] at t
  split at t
  · next e => exact t.transit g u h s n l b a f.symm (.inr e) r
  next e => exact t.transit g u h s l n a b f (.inl e) r

end Memo
end
end FastLDMI.Blocking.Route.Pipe
