import FastLDMI.Blocking.Pipe.Tier.NovelIncoming

/-! At the end of a stage all credits other than the next boundary may be discarded. -/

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

variable {r : Reader I X}

variable {b₀ b₁ b₂ : Memo X I K}
    {s₀ s₁ s₂ s₃ : Tape X I K (Journal X Y I K)}
    {ok : Journal X Y I K → Prop}
    {p₀ p₁ p₂ : Notice X I K (Journal X Y I K)}
    {b : Receiver X I K (Journal X Y I K)}
    {a a' : Arrival X I K (Journal X Y I K)}
    {ys zs : List (Arrival X I K (Journal X Y I K))}
open Spool Conveyor


variable {sz sz₁ sz₂ : List (Chit I X K)} {hit : Bool}

variable {m m₁ m₂ : ActiveTape X I K} {q₀ q₁ q₂ q₃ : FullTape X Y I K}
    {a₀ a₁' a₂' : FullNotice X Y I K} {sink : Sink X Y I K}
    {J₀ J₁ J₂ : Journal X Y I K} {n : ℕ}

variable {parent : TaskB I X K} {scene : Face I X K} {trail : TrailB I X K}
    {hook : Hook I X K} {mode skip : Bool} {loan : Option (X × X)}
    {src dst via : Cursor I X K} {gas : Spool.Bill I}
    {letters : List (Mail X I K)} {drv : DriveB I X K}

variable {o₀ o₁ o₂ : List (Mail X I K)} {n₀ n₁ n₂ f₀ f₁ f₂ : ℕ}

variable {listed : Finset X} {δ : Deck I X} {b₃ : Memo X I K}
    {letter : Mail X I K}

variable {notice notice₀ notice₁ notice₂ : FullNotice X Y I K}

variable {fee₀ fee₁ fee₂ : ℕ}

variable {tree : Lane.Tree I}
variable {b b' : FullReceiver X Y I K} {a a' : FullArrival X Y I K}
    {qs : List (Packet I X K)} {rs : List (FullArrival X Y I K)}
    {da db : Spool.Bill I}

variable {d : Link X I K} {p : Ports X} {width : ℕ}
    {result : Journal X (Receiver X I K d.Queue) I K}
    {rs' : List (Arrival X I K d.Queue)} {ans₀ : Arrival X I K d.Queue}

variable {cap : ℕ} {hs : List (Finset I)} {loads : List Census}
    {qend : d.Queue} {lower : Assembly I (Mail X I K)}

variable {D₀ : Type} {bids : List (Bid D₀ I K)} {out : Ending D₀ d}
    {stamp : ℕ → X} {bid : Bid D₀ I K} {u₀ u₁ : d.Queue}

variable {quota : ℕ} {b₄ b₅ : Spool.Bill I}


theorem outgoing
    (g : Seeded A S L c cap μ)
    (k : Native c (L \ S) U)
    (h : Coherent c S L (U.image c.ord) (startAt c A S L d μ).tape qs)
    (u : Ready A S L c (fun _ => True) ans₀.final.tape)
    (y : Reportable c (L \ S) (labels (U.image c.ord) qs) ans₀.final.tape d.dispatcher)
    (a : 10 * (labels (U.image c.ord) qs).card + 10 * pairs (U.image c.ord) qs ≤
      10 * (U.image c.ord).card + budget + 20 * (U ∩ c.H).card)
    (l : Balance (readAt c p S (L \ c.H) (U \ c.H) hs)
      c (L \ S) (U.image c.ord) (U.image c.ord) (labels (U.image c.ord) qs)
      (startAt c A S L d μ) ans₀ (pairs (U.image c.ord) qs) fee₀) :
    ∃ w, Boundary c p S (L \ c.H) (U \ c.H) hs A d ans₀.final.tape.child w ∧
      fee₀ + w ≤ budget + 130 * (U ∩ c.H).card + 100 := by
  let r := readAt c p S (L \ c.H) (U \ c.H) hs
  let n := ans₀.final.tape.demand Journal.meter - ((L \ S) \ c.H).card
  have z : ans₀.final.tape.demand Journal.meter = ((L \ S) \ c.H).card + n :=
    (Nat.add_sub_of_le (later_weight g u)).symm
  have b := stage_outbound g.order h u y z.le
  refine ⟨10*n + 10*expense r ans₀.final.tape,⟨n,?_,?_⟩,?_⟩
  · rw [earlier_rows];exact b
  · exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (Nat.le_add_right ..))
  have t := stock_start (d:=d) g k
  have q : bonus ans₀.reply 100 ≤ 100 := by unfold bonus;split <;> omega
  unfold Balance at l
  rw [out_start g,total,z] at l
  unfold r
  omega

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

