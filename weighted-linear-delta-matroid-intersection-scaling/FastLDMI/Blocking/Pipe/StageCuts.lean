import FastLDMI.Blocking.Pipe.PaidSplits

/-! Across the entire stage, every retained extra split consumes one native active ordinary label. The bound includes the final successful event. -/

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

theorem Stream.cuts (g : Deck.Good A S L c.H okay step)
    (meter : Deck.Meters step okay m)
    (u : Receptive A S L c okay b) (t : Traced c (L \ S) F courier b)
    (d : Coherent c S L F b.tape qs)
    (n : Space c (L \ S) n₀ b F) (z : (labels F qs).card ≤ n₀)
    (p : Stream A S L c step b qs ys a)
    (r : Required c F a.paid) :
    a.retained ≤ 6 * a.active + held b c (L \ S) F := by
  induction p generalizing F with
  | nil => exact Nat.zero_le _
  | win v _ => exact v.actual u t d.first r
  | more v e q ih =>
    have y := v.charge g meter u t d.first n.room (r.sub subset_union_left)
    have a := v.valid g u d.first n.room
    obtain ⟨f,h⟩ := v.shield g u d.first n.room
    have n' := n.transfer u v a e ((card_le_card labels_one).trans z)
    have l := ih a.state y.ledger (d.next f h) n' z
      ((r.sub subset_union_right).enlarge Packet.enlarges)
    have w := y.cuts
    rw [e,carry,bonus] at w
    simp only [Arrival.cont]
    omega

theorem Stream.marks (g : Deck.Good A S L c.H okay step)
    (meter : Deck.Meters step okay m) (q : Quiet courier m y₀) (v : okay y₀)
    (l : Seeded A S L c n₀ μ) (u : Native c (L \ S) U)
    (d : Inflow c A S L U n₁ (c.launch (L \ S) A y₀ μ).tape qs)
    (z : 2 * U.card + n₁ ≤ n₀)
    (p : Stream A S L c step (c.launch (L \ S) A y₀ μ) qs ys a)
    (r : Required c (U.image c.ord) a.paid) :
    a.retained ≤ 6 * a.active + 4 * (U ∩ c.H).card := by
  have z₀ := d.budget.trans z
  have n := l.ready ((card_le_card labels_mono).trans z₀) (A:=A) (y₀:=y₀)
  have w := p.cuts g meter (l.start v) (l.traced u q) d.consistent n z₀ r
  apply w.trans
  refine Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro i m
  obtain ⟨t,f⟩ := mem_filter.mp m
  obtain ⟨j,h,e⟩ := mem_image.mp f
  obtain rfl := l.order.injective e
  exact mem_inter.mpr ⟨h,(mem_inter.mp t).2⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
