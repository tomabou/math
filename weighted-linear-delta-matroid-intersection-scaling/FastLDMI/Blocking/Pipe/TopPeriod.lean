import FastLDMI.Blocking.Pipe.ActualVolume

/-! A concrete deterministic root scan for a static DAG period and arbitrary ordered terminal requests. -/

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

namespace Bank
variable {n : ℕ}

def stampAt (n cap i : ℕ) : Label n cap :=
  if h : i < spare n cap then fresh n cap ⟨i,h⟩ else numbers n cap 0

theorem stamps (h : n₀ ≤ cap) :
    Stamps (list n cap) n₀ (stampAt n cap) := by
  have l : n₀ ≤ spare n cap := by unfold spare;omega
  refine ⟨?_,?_⟩
  · intro i m
    rw [stampAt,dif_pos (m.trans_le l)]
    exact fresh_mem _
  intro i u j v e
  rw [stampAt,stampAt,dif_pos (u.trans_le l),dif_pos (v.trans_le l)] at e
  exact congrArg Fin.val (fresh_injective e)

abbrev Schedule (o : Arms.Dag.Order I) (A : I → I → K) (S L : Finset I)
    (φ : I → I) (width depth cap : ℕ) :=
  Ending D₀ (program o A S L φ width depth cap)

def Period (o : Arms.Dag.Order I) (A : I → I → K) (S L : Finset I)
    (φ : I → I) (width depth cap : ℕ) (bids : List (Bid D₀ I K))
    (out : Schedule (D₀:=D₀) o A S L φ width depth cap) :=
  let d := program o A S L φ width depth cap
  Scan o S L (stampAt _ cap) d d.first φ bids out

theorem period (h : Guide A S L) (v : Palette A S L φ)
    (w : Fintype.card I ≤ width * depth)
    (n : 2 * Fintype.card I + 2 * bids.length + depth ≤ cap) (o : Arms.Dag.Order I) :
    ∃ out, Period o A S L φ width depth cap bids out ∧
      Actual A S L (machine o φ cap) (list _ cap) (ports _ cap) cap
        (rows (L \ S) width depth) out ∧
      out.ordered = bids ∧ out.size + out.unused.length = bids.length ∧
      (out.winner = none → out.unused = []) ∧
      ∀ t, Period o A S L φ width depth cap bids t → out = t := by
  have g := program_valid (o:=o) (cap:=cap) h v w
  obtain ⟨b,q⟩ := scan g.sound o (stampAt _ cap) (program o A S L φ width depth cap).first φ bids
  have k := q.accounted g h v sockets (stamps (by omega)) (by rw [rows_length];exact n)
  obtain ⟨l,u,j⟩ := q.prefix
  exact ⟨_,q,k,l,u,j,fun _ r => q.unique g.sound r⟩

end Bank
end Memo
end
end FastLDMI.Blocking.Route.Pipe
