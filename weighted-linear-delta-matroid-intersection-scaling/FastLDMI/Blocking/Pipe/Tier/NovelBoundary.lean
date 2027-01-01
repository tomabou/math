import FastLDMI.Blocking.Pipe.Tier.NovelStream

/-! A cross-stage bill for sent width and pairs of previously unseen identifiers. -/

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


theorem Driven.rows (h : Driven A S L c mode b qs a U fee₀)
    (z : logB b = []) (w : wins a.reply = hit)
    (f : ordinary c a.paid ⊆ U) :
    ∃ cgs da db,
      Row (cart (inspect (block c.H A) (L \ S) c)) (front b) qs cgs hit da ∧
      Row (dropB mode A S L c) (∅,rear b) cgs (logB a.final) hit db ∧
      Headers qs cgs ∧
      Moderated mode U (da.join db) (24*qs.length + 15*a.retained + 3*a.visits)
        fee₀ := by
  obtain ⟨F,Z,_,_,_,l,k,g,n,r,v,d,t,m⟩ := h ∅
  rw [z,List.nil_append] at g
  rw [g,←w]
  generalize wins a.reply = won at l k ⊢
  refine ⟨Z,_,_,?_,?_,m,union_subset n (r.trans f),t,by simpa [Bill.join,v]⟩
  · cases won with
    | true => exact l
    | false => exact Ride.endAt l (f:=.notify a.final.forecast a.final.gate) rfl
  cases won with
  | true => exact k
  | false =>
    exact Ride.endAt k
      (f:=fun z => (grant c (L \ S) F z,ingest a.final.forecast (trim a.final.tape) z.1)) rfl

def readAt (c : Machine I X) (p : Ports X) (S L U : Finset I)
    (hs : List (Finset I)) : Reader I X :=
  ⟨c.slab (hs.headD ∅),p,S,L,U⟩

def Boundary (c : Machine I X) (p : Ports X) (S L U : Finset I)
    (hs : List (Finset I)) (A : I → I → K) (d : Link X I K) (s : d.Queue) (budget : ℕ) :=
  ∃ n, Outbound c.ord A (L \ S) U n d.dispatcher Journal.meter s ∧
    let r := readAt c p S L U hs
    10*n + 10*pairs r.start (r.pack s.log) ≤ budget

theorem initial_boundary
    (e : Feed A S L U c μ cap width d qend R hit) :
    Boundary c p S L U hs A d qend (10*width + 10*qend.serial) := by
  refine ⟨_,e.contract,Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (pairs_le.trans ?_))⟩
  rw [Reader.pack,readMail,List.length_map]
  exact List.length_filter_le _ _

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

