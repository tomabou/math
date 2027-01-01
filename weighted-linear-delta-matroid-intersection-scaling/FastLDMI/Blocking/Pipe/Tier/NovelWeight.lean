import FastLDMI.Blocking.Pipe.Tier.NovelBoundary

/-! Fresh arrivals and fresh incoming pairs cost at most the previous boundary plus two units per native name. -/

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


theorem out_start
    (g : Seeded A S L c cap μ) :
    total (readAt c p S (L \ c.H) (U \ c.H) hs)
      (startAt c A S L d μ).tape = 10 * ((L \ S) \ c.H).card := by
  let r := readAt c p S (L \ c.H) (U \ c.H) hs
  have t : ((startAt c A S L d μ).tape.listed.image r.name) ⊆ r.start := by
    change (((L \ S) \ c.H).image c.ord).image _ ⊆ _
    rw [← earlier_rows]
    exact subset_union_right
  have e : expense r (startAt c A S L d μ).tape = 0 := by
    change r.amount _ [] = 0
    rw [Reader.amount,Reader.seen]
    have empty : r.pack (K:=K) [] = [] := rfl
    rw [empty,pairs,labels_nil,sdiff_eq_empty_iff_subset.mpr t,card_empty]
  unfold total
  rw [e,Tape.demand]
  have y : Journal.meter (startAt c A S L d μ).tape.child = 0 := rfl
  rw [y,zero_add,Nat.mul_zero,Nat.add_zero,g.listed]

theorem stock_start (g : Seeded A S L c cap μ) (u : Native c (L \ S) U) :
    stock c (L \ S) (U.image c.ord) (U.image c.ord) (startAt c A S L d μ) ≤
       110 * (U ∩ c.H).card := by
  have m : mass c (L \ S) (U.image c.ord) (startAt c A S L d μ).forecast ≤
      (U ∩ c.H).card := by
    apply card_le_card
    intro i n
    obtain ⟨t,f⟩ := mem_filter.mp n
    obtain ⟨j,h,e⟩ := mem_image.mp f
    obtain rfl := g.order.injective e
    exact mem_inter.mpr ⟨h,(mem_inter.mp t).2⟩
  have x : (c.available (startAt c A S L d μ).tape (U.image c.ord)).card ≤
      (U ∩ c.H).card := u.unlisted
  have y := (pieces_upper (c:=c) (s₀:=(startAt c A S L d μ).tape)
    (F:=U.image c.ord)).trans x
  unfold stock credit
  omega

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

