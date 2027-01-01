import FastLDMI.Blocking.Pipe.Branding

/-! The initial channel satisfies every precondition of the multistage DP2 estimate. -/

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

variable {j : Packet I X K} {z₀ z₁ z₂ : X → X}

variable {b : Receiver X I K Y} {a a' : Arrival X I K Y}

variable {qs rs : List (Packet I X K)} {b₁ b₂ : Receiver X I K Y}
    {a₀ a₁ a₂ : Arrival X I K Y}

variable {ys zs : List (Arrival X I K Y)}

variable {ms ns : List (Mail X I K)} {idx : Y → ℕ} {win : Bool} {y₂ : Y}
    {letter : Mail X I K}

variable {sink : Sink X Y I K} {s t t' : Journal X Y I K}

variable {p : Ports X} {budget : ℕ} {a₁ a₂ : X}

variable {service : Sink X (Receiver X I K Y) I K}
    {a₀ a₁ a₂ : Arrival X I K Y}
    {src dst : Journal X (Receiver X I K Y) I K}

variable {d u : Link X I K} {cap width depth : ℕ}
    {endq : d.Queue} {hs : List (Finset I)}

variable {D₀ : Type} {stamp : ℕ → X} {v₀ v₁ v₂ : d.Queue}

variable {bid : Bid D₀ I K} {bids failed pending : List (Bid D₀ I K)}

variable {out out' : Ending D₀ d} {hit : Hit D₀ I K}

theorem Scan.feed {p₁ : Ports X} (p : Scan o S L stamp d d.first c.base bids out)
    (g : Palette A S L c.base)
    (h : Sockets c μ p₁ cap)
    (t : Stamps μ bids.length stamp) (v : bids.length ≤ cap) :
    Feed A S L (invoices (L \ S) c.base out.paid) c μ cap (2 * out.size)
      d out.next out.paid out.winner.isSome := by
  obtain ⟨z,w,r⟩ := p.log
  have y := p.prefix.2.1
  have i (j) (m : j ∈ out.next.log) : j.number < bids.length :=
    (r.runs _ m).2.trans_le (by omega)
  have f (e x) (m : out.next.seen e x) : e ∈ μ := by
    obtain ⟨j,k,rfl,_⟩ := z.lookup m
    exact t.fresh _ (i j k)
  refine ⟨invoices_native g,invoices_cover,p.history,?_,fun _ _ m => .inr (f _ _ m),?_⟩
  · refine ⟨(range out.next.serial).image stamp,?_,?_,?_,?_⟩
    · have l : out.next.meter ≤ out.next.serial := List.countP_le_length
      have b : ((range out.next.serial).image stamp).card ≤ out.next.serial :=
        card_image_le.trans (card_range _).le
      omega
    · apply disjoint_left.mpr
      intro e m b
      obtain ⟨j,r,rfl⟩ := mem_image.mp m
      have u := mem_range.mp r
      exact h.wires.ring _ (t.fresh _ (by omega)) (image_mono _ (subset_univ _) b)
    · intro e x s
      obtain ⟨j,m,rfl,_⟩ := z.lookup s
      exact .inl (mem_image_of_mem _ (mem_range.mpr (r.runs _ m).2))
    intro e x y a b
    obtain ⟨j,l,rfl,rfl⟩ := z.lookup a
    obtain ⟨k,m,u,rfl⟩ := z.lookup b
    obtain rfl := r.distinct _ l _ m (t.single _ (i _ l) _ (i _ m) u)
    rfl
  unfold serialBudget
  omega

end Memo
end
end FastLDMI.Blocking.Route.Pipe
