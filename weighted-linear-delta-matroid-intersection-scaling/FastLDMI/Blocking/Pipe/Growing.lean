import FastLDMI.Blocking.Pipe.PeriodPrice

/-! Adding newly opened positions to the virtual DAG preserves all old colors and assigns singleton classes to the new ordinary rows. -/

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

structure Grows (A B : I → I → K) (S L R : Finset I) : Prop where
  rows : L ⊆ R
  guide : Guide B S R
  entries : ∀ j ∈ L \ S, ∀ i ∈ R, B j i = if i ∈ L then A j i else 0

theorem Grows.dyes {u : I → K} (x : Grows A B S L R) (g : Dye A S L U u) :
    Dye B S R U (fun i => if i ∈ L then u i else 0) := by
  refine ⟨g.sub.trans (sdiff_subset_sdiff x.rows Subset.rfl),?_,?_⟩
  · obtain ⟨i,v,m⟩ := g.lit
    exact ⟨i,sdiff_subset_sdiff x.rows Subset.rfl v,by dsimp only;rw [if_pos (mem_sdiff.mp v).1];exact m⟩
  intro j m
  obtain ⟨b,h⟩ := g.one _ m
  refine ⟨b,?_⟩
  intro i n
  obtain ⟨k,e⟩ := mem_sdiff.mp n
  dsimp only
  rw [x.entries _ (g.sub m) _ k]
  split
  · next y => exact h _ (mem_sdiff.mpr ⟨y,e⟩)
  exact (mul_zero _).symm

theorem Grows.palette (x : Grows A B S L R) (g : Palette A S L φ) :
    Palette B S R (renew (L \ S) (R \ S) φ) := by
  refine ⟨fun _ => renew_first,fun _ => renew_low,?_⟩
  intro i k
  by_cases n : i ∈ L \ S
  · rw [renew_in k n]
    obtain ⟨v,z⟩ := g.valid _ n
    have e := z.sub.trans (sdiff_subset_sdiff x.rows Subset.rfl)
    rw [inter_eq_left.mpr e]
    exact ⟨_,x.dyes z⟩
  rw [renew_out k n]
  exact ⟨_,x.guide.base k⟩

theorem balance_grow :
    balance U (renew T U φ) ≤ balance T φ + 2 * (U \ T).card := by
  have m := renewal (T:=T) (U:=U) (φ:=φ)
  have k := sdiff_balance (T:=T) (U:=U)
  unfold balance
  omega

end Memo
end
end FastLDMI.Blocking.Route.Pipe
