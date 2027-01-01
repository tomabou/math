import FastLDMI.Blocking.Pipe.Tier.NovelOne

/-! Telescoping the expense of all work performed by one pipeline stage. -/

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


theorem Balance.chain
    (x : Balance r c T O F G b a w₀ fee₀)
    (k : a.reply = .loss W)
    (y : Balance r c T O G E a.final a' w₁ fee₁) :
    Balance r c T O F E b (a.cont a') (w₀+w₁) (fee₀+fee₁) := by
  unfold Balance at *
  rw [k,carry,bonus] at x
  simp only [Arrival.cont]
  omega

theorem stream_paid
    (g : Deck.Good A S L c.H ok (logged sink))
    (u : Receptive A S L c ok b)
    (t : Traced c (L \ S) F (journal sink) b)
    (d : Coherent c S L F b.tape qs)
    (n : Space c (L \ S) n₀ b F) (z : (labels F qs).card ≤ n₀)
    (r₀ : Required c F a.paid)
    (pool : Pool c (L \ S) O F)
    (w : r.L = L \ c.H)
    (h : Keeps A (L \ S) c b.forecast U)
    (v : Stream A S L c (logged sink) b qs ys a)
    (f : Covered c.base (L \ S) U a.paid) :
    ∃ cost ≤ a.retained, Driven A S L c true b qs a U cost ∧
      Balance r c (L \ S) O F (labels F qs) b a (pairs F qs) cost := by
  induction v generalizing F with
  | nil =>
    refine ⟨0,le_rfl,?_,?_⟩
    · intro F
      exact ⟨_,_,_,_,_,Ride.stay,Ride.stay,(List.append_nil _).symm,
        empty_subset _,empty_subset _,rfl,by simp [Bill.empty],le_rfl,by simp [Headers]⟩
    simp [Balance,labels_nil,Receiver.idle,pairs,carry,bonus]
  | win v _ =>
    obtain ⟨p,k,y,x,_⟩ := single_edge g u t d.first n.room r₀ pool w h v f
    exact ⟨_,k,y,x⟩
  | @more b j a W qs ys q v e _ ih =>
    have L₀ := r₀.sub subset_union_left
    obtain ⟨p,k,y,x,i⟩ := single_edge g u t d.first n.room L₀ pool w h v
      (fun _ m => f _ (mem_union_left _ m))
    have l := v.charge g journal_meter u t d.first n.room L₀
    have a₀ := v.valid g u d.first n.room
    obtain ⟨t₁,t₂⟩ := v.shield g u d.first n.room
    have n' := n.transfer u v a₀ e ((card_le_card labels_one).trans z)
    have e₀ : wins a.reply = false := by rw [e]; rfl
    obtain ⟨p',k',y',x'⟩ := ih a₀.state l.ledger (d.next t₁ t₂) n' z
      ((r₀.sub subset_union_right).enlarge Packet.enlarges)
      (pool.extend d.first) (i e₀) (fun _ m => f _ (mem_union_right _ m))
    exact ⟨_,Nat.add_le_add k k',y.cons e₀ y',x.chain e x'⟩

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

