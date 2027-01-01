import FastLDMI.Blocking.Pipe.Chopping

/-! One finite set of slots supports all the slabs and arbitrary shrinking live sets. -/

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

theorem transmitted.mono (d : transmitted c T μ e) (u : T ⊆ U) :
    transmitted c U μ e := d.imp_left fun h => image_mono _ u h

theorem TerminalSlot.restrict (d : TerminalSlot c U μ e) (u : T ⊆ U) :
    TerminalSlot c T μ e := ⟨fun h => d.1 (image_mono _ u h),d.2⟩

theorem Wiring.restrict (d : Wiring c U μ budget p) (u : T ⊆ U) :
    Wiring (c.slab H) T μ budget p := by
  refine ⟨d.order,fun a m v => d.ring _ m (image_mono _ u v),?_,?_,?_,d.numbers,?_⟩
  · intro a m
    exact (d.left _ ((show transmitted c T μ a from m).mono u)).restrict u
  · intro i m
    exact (d.right _ m).restrict u
  · intro a b m n e
    exact d.tags _ _ (transmitted.mono m u) (transmitted.mono n u) e
  intro a m i k
  exact d.separate _ (transmitted.mono m u) _ k

structure Sockets (c : Machine I X) (μ : List X) (p : Ports X) (cap : ℕ) : Prop where
  wires : Wiring c univ μ (serialBudget cap) p
  nodup : μ.Nodup
  room : 4 * Fintype.card I + 6 + 6 * cap ≤ μ.length

theorem Sockets.seed (s : Sockets c μ p cap) (h : Guide A S L)
    (v : Palette A S L c.base) (a : FinalSlab (L \ S) H) :
    Seeded A S L (c.slab H) cap μ := by
  have l := s.wires.restrict (H:=H) (subset_univ (L \ S))
  refine ⟨⟨l.order,s.nodup,l.ring,?_⟩,h,a.scheme h v,v⟩
  exact le_trans (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ (card_le_univ _)) le_rfl) le_rfl) s.room

end Memo
end
end FastLDMI.Blocking.Route.Pipe
