import FastLDMI.Blocking.Pipe.Tier.NovelConvoy

/-! Full-width work in a whole period is linear in its volume, including in the compressed regime. -/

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


theorem light_traffic (z : Scan c.row S L stamp d d.first φ bids out)
    (g : Cascade A S c μ p cap L hs d)
    (f : Feed A S L U c μ quota width d out.next out.paid out.winner.isSome)
    (h : 2 * U.card + width + hs.length ≤ quota) (v : quota ≤ cap)
    :
    ∃ loads a, Traversed A S c μ p cap L U width hs d out.next out.paid
      out.winner.isSome loads ∧
      Counted quota U hs loads ∧
      Test (traffic true A S c μ p L hs stamp) (taken out) out.winner.isSome a ∧
      a.columns ⊆ U ∧
      a.ticks ≤ (loads.map freight).sum + 2*out.next.serial + 4*out.size ∧
      a.full ≤ out.size + (if true then (loads.map Census.retained).sum else 0) ∧
      a.full ≤ out.size + (10*width + 10*out.next.serial + 130*U.card + 100*hs.length) := by
  obtain ⟨_,q,ms,e,r⟩ := trigger z
  obtain ⟨loads,a,t,u,k,l,i⟩ := light_convoy g f h v (initial_boundary f)
  have y : out.next.log = ms := e
  rw [y] at k
  have w := mount_test (all_marked q) (mount_test r k)
  refine ⟨_,_,t,u,w,?_,?_,?_,?_⟩
  · simpa only [markedBill,sourceBill,Bill.join,empty_union] using l.known
  · have m := l.ticks
    simp only [markedBill,sourceBill,Bill.join,taken_length]
    omega
  · simpa only [markedBill,sourceBill,Bill.join,taken_length,Nat.zero_add] using
      Nat.add_le_add_left l.full out.size

  simpa only [markedBill,sourceBill,Bill.join,taken_length,Nat.zero_add] using
    Nat.add_le_add_left i out.size

theorem light_timed (g : Cascade A S c μ p cap L hs d)
    (h : Guide A S L) (v : Palette A S L c.base)
    (l : Sockets c μ p cap) (s : Stamps μ bids.length stamp)
    (n : 2 * Fintype.card I + 2 * bids.length + hs.length ≤ cap)
    (t : Scan c.row S L stamp d d.first c.base bids out) :
    ∃ loads a, Timed true c A S L μ p cap hs stamp bids out loads a ∧
      a.full ≤ 100 * out.volume (L \ S) c.base hs.length := by
  have r := t.feed v l s (by omega)
  have e := t.log.2.1
  have m : Feed A S L (invoices (L \ S) c.base out.paid) c μ
      (out.volume (L \ S) c.base hs.length) (2 * out.size)
        d out.next out.paid out.winner.isSome := by
    refine ⟨r.active,r.paid,r.history,r.contract,r.labels,?_⟩
    unfold serialBudget Ending.volume
    omega
  obtain ⟨loads,a,y,b,k,i,j,w,x⟩ := light_traffic t g m le_rfl (t.storage n)
  refine ⟨_,_,⟨y,b,t.valid g.sound h v,k,(trigger t).1,i,j,w⟩,?_⟩
  unfold Ending.volume
  omega

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

