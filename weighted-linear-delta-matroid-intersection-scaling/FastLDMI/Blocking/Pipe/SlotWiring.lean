import FastLDMI.Blocking.Pipe.SlotRange

/-! Disjoint alias, serial and temporary intervals yield a concrete valid program for every row partition. -/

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

namespace Bank
variable {n : ℕ}

theorem copy_val {e : Label n cap} (m : e.val < block n cap) :
    ((ports n cap).copyTag e).val = block n cap + e.val := by
  simp [ports,copies,m]

theorem serial_val (m : n₀ < serialBudget cap) :
    ((ports n cap).serial n₀).val = 2 * block n cap + n₀ := by
  simp [ports,numbers,m]

theorem wiring : Wiring (machine o base cap) univ (list _ cap)
    (serialBudget cap) (ports _ cap) := by
  refine ⟨reverse,?_,?_,?_,?_,?_,?_⟩
  · intro e v m
    exact not_lt_of_ge (listed v).1 (index m)
  · intro e v
    apply outside
    rw [copy_val (within v)]
    exact Nat.le_add_right ..
  · intro i m
    apply outside
    rw [serial_val m]
    omega
  · intro a b h v e
    have t := congrArg Fin.val e
    rw [copy_val (within h),copy_val (within v)] at t
    exact Fin.ext (Nat.add_left_cancel t)
  · intro i h j v e
    have t := congrArg Fin.val e
    rw [serial_val h,serial_val v] at t
    exact Nat.add_left_cancel t
  intro a h i v e
  have t := congrArg Fin.val e
  have f := within h
  rw [copy_val f,serial_val v] at t
  omega

theorem sockets : Sockets (machine o base cap) (list _ cap) (ports _ cap) cap :=
  ⟨wiring,list_nodup,list_length.ge⟩

theorem valid (h : Guide A S L) (v : Palette A S L base) (a : Chopped (L \ S) hs) :
    Cascade A S (machine o base cap) (list _ cap) (ports _ cap) cap L hs
      (cascade A S (machine o base cap) (list _ cap) (ports _ cap) L hs) :=
  cascade_valid sockets h v a

end Bank
end Memo
end
end FastLDMI.Blocking.Route.Pipe
