import FastLDMI.Blocking.Pipe.Tier.NovelProfit

/-! If one endpoint already has a proxy, the comparison cannot release two new components. -/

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


namespace Novel
variable {O P₀ Z₀ : Finset X} {w₀ w₁ : ℕ}

theorem Profit.proxy (u : Ready A S L c okay s₀)
    (v : Admissible c S L F s₀ j) (l : F ⊆ s₀.book.used) (h : O ⊆ F)
    (t : Stage (j.start s₀) p₀.next n₀)
    (a : Limit c m (j.start s₀) (j.names O) p₀ n₁)
    (e : p₀.reply = .loss W)
    (p : ¬ (c.proxy (j.start s₀) j.a = none ∧ c.proxy (j.start s₀) j.b = none))
    (q : p₀.next.book.key j.a = p₀.next.book.key j.b) :
    Profit c O F m s₀ j p₀.next 0 := by
  obtain ⟨y,z,k,w⟩ := v.activate u
  have i : c.proxy p₀.next j.a ≠ none :=
    fun g => p ⟨t.proxies y k.1 g,t.proxies y w.1 ((absent_iff q).mp g)⟩
  have f := mt (absent_iff q).mpr i
  have r := card_le_card (z.available u (h.trans l))
  have L := (v.deposit (m:=m) u l).used
  have d : (j.start s₀).demand m = s₀.demand m := by
    rw [Tape.demand,Packet.static.1,Packet.static.2.1];rfl
  have b := admission u l v
  have x := (tied_closed (F:=F) i f).trans (pieces_le u (z.chain t) l)
  have n := loose_demand (a₁:=j.a) (a₂:=j.b) (O:=O) a e
  have inc : F.card ≤ (j.names F).card := card_le_card Packet.enlarges
  unfold Profit credit
  unfold loose at n
  by_cases g : c.proxy (j.start s₀) j.a = none
  · rw [if_pos g, if_neg (fun a => p ⟨g,a⟩)] at n
    have jx := one_closed y t L (mem_filter.mpr ⟨Packet.left,g⟩) i
    omega
  rw [if_neg g] at n
  split at n
  · next q =>
      have jx := one_closed y t L (mem_filter.mpr ⟨Packet.right,q⟩) f
      omega
  omega

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

