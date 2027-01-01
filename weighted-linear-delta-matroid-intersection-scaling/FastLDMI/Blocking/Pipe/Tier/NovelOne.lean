import FastLDMI.Blocking.Pipe.Tier.NovelDriven

/-! Operational charging for one admitted input edge. -/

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


theorem single_edge
    (g : Deck.Good A S L c.H ok (logged sink))
    (u : Receptive A S L c ok b)
    (t : Traced c (L \ S) F (journal sink) b)
    (d : Admissible c S L F b.tape j)
    (n : roomFor c (L \ S) b ≤ b.tape.spare.length)
    (r₀ : Required c F a.paid)
    (pool : Pool c (L \ S) O F)
    (w : r.L = L \ c.H)
    (h : Keeps A (L \ S) c b.forecast U)
    (v : Receive A S L c (logged sink) b j a)
    (f : Covered c.base (L \ S) U a.paid) :
    ∃ cost ≤ a.retained, Driven A S L c true b [j] a U cost ∧
      Balance r c (L \ S) O F (j.names F) b a (first F j) cost ∧
      (wins a.reply = false → Keeps A (L \ S) c a.final.forecast U) := by
  have y := v.charge g journal_meter u t d n r₀
  cases v with
  | skip e => exact ⟨0,le_rfl,driven_skip h.1 e,skip_paid u t d e pool,fun _ => h⟩
  | @call tr p m z v =>
    have report := y.ledger.legal
    rw [Receiver.after] at report
    obtain ⟨cost,k₀,w₀,x₀⟩ := call_paid g u t d z v n pool w report r₀
    refine ⟨cost,k₀,?_,x₀,?_⟩
    · obtain ⟨sz,s,k⟩ := w₀
      have u := z.here h.1
      have r : Covered c.base (L \ S) U p.paid := f
      obtain ⟨d,l⟩ := s.bound (z.distinct h.1)
      have o := sent_active m (echo_ask h.1 z) s
      obtain ⟨a,j₀,i,a₀,a₁⟩ := advance_cart (A:=A) (b:=b) (notice:=p) o
      have b₀ := advance_tight (b:=b) (j:=j) (notice:=p) (tree:=tr) k
      refine single_driven h.1 (s.honest (u.trans h.1.later)) j₀ ?_ a₀ b₀ ?_
      · rw [i,item_free]; exact l.trans (kept h r u)
      change a.ticks + (1+(budgetB sz p.visits+1)) ≤
        24*1 + 15*part tr p.paid + 3*p.visits
      rw [List.length_cons] at a₁
      unfold budgetB
      omega
    intro e
    change wins p.reply = false at e
    cases m : p.reply with
    | win π => rw [m] at e;contradiction
    | loss W =>
      have x : tr.visited ⊆ p.paid := v.retired m
      simp only [Receiver.advance,m]
      exact onward h f x (z.here h.1)

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

