import FastLDMI.Blocking.Pipe.Delivery

/-! Recording temporary inputs and linking persistent names preserves the forwarding invariant. -/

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

theorem Reportable.orderly (r : Reportable c (L \ S) F s₀ courier)
    (u : Ready A S L c okay s₀) (h : Access c (L \ S) F) :
    Orderly (L \ S) (c.deck s₀ e) :=
  ⟨h.order,fun _ t => ⟨r.ords _ t,fun m => u.shared _ (mem_sdiff.mpr ⟨t,m⟩)⟩⟩

theorem Reportable.write (r : Reportable c (L \ S) F s₀ courier)
    (u : Ready A S L c okay s₀) (v : e ∉ s₀.book.used) (flag : Bool) :
    Reportable c (L \ S) F (s₀.write e μ x flag) courier := by
  have l : s₀.listed ⊆ (s₀.write e μ x flag).listed := by
    cases flag
    · exact Subset.rfl
    exact subset_insert ..
  have a := r.catalog.add (x:=x) u.valid v (Eligible.fresh u v)
  refine ⟨r.toLedger.next u.known (Persists.add u.valid v) a l,?_⟩
  intro i n q
  cases flag
  · exact r.ords _ n q
  rcases mem_insert.mp q with j|m
  · exact (v (j ▸ (u.tracks.ordinary i n).1)).elim
  exact r.ords _ n m

theorem Reportable.attach (r : Reportable c T F s₀ courier)
    (h : Public c.H s₀.listed s₀.book)
    (x : a₁ ∈ s₀.book.used) (y : a₂ ∈ s₀.book.used)
    (l : Eligible c.ord c.base T F a₁) (p : Eligible c.ord c.base T F a₂) :
    Reportable c T F (s₀.attach a₁ a₂ U) courier :=
  ⟨r.toLedger.next h Persists.link (r.catalog.link x y l p) Subset.rfl,r.ords⟩

theorem Reportable.load (r : Reportable c (L \ S) F s₀ courier)
    (u : Ready A S L c okay s₀) (v : e ∉ s₀.book.used)
    (y : a₂ ∈ s₀.book.used) (p : Eligible c.ord c.base (L \ S) F a₂)
    (b : Blank c.H (c.delta s₀ a₁ a₂)) :
    Reportable c (L \ S) F (c.load s₀ a₁ a₂ e μ) courier := by
  let t := s₀.write e μ (c.delta s₀ a₁ a₂) true
  have a : Reportable c (L \ S) F t courier := r.write u v true
  have d : Persists s₀.book t.book := .add u.valid v
  unfold Machine.load
  split
  · refine a.attach ?_ (mem_insert_self ..) (d.sub y) (Eligible.fresh u v) p
    intro j n
    rcases mem_insert.mp n with z|z
    · subst j
      exact ⟨new_name.1,by rw [show t.book.val e = _ from new_name.2];exact b⟩
    exact (u.known.mono d) _ z
  exact a

end Memo
end
end FastLDMI.Blocking.Route.Pipe
