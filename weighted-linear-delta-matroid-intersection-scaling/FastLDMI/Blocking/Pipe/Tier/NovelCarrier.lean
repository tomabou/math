import FastLDMI.Blocking.Pipe.Tier.NovelSender

/-! Transport of the refined bill through row dispatch, prefetch and retirement. -/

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


theorem light_carrier
    (z : Shipment A S L U c μ p width d result R hit rs' ans₀)
    (g : Seeded A S L c cap μ)
    (s : SoundSink A S (L \ c.H) d.sink)
    (t : Native c (L \ S) U)
    (f : Covered c.base (L \ S) U R) (q : 2 * U.card + width ≤ cap)
    (u : Driven A S L c mode (startAt c A S L d μ) (readMail p c S L result.log) ans₀ U fee₀) :
    ∃ a, Moderated mode U a (5*loadB (measured (d:=d) result.serial ans₀))
        fee₀ ∧
      ∀ ⦃lower : Assembly I (Mail X I K)⦄ ⦃b⦄, Test lower ans₀.final.tape.child.log hit b →
        Test (carrier mode A S L c μ p lower) result.log hit (a.join b) := by
  have v := f.mono z.charged
  have r : ordinary c ans₀.paid ⊆ U := by
    refine image_subset_iff.mpr ?_
    intro i m
    exact v _ (mem_inter.mp m).1 (g.scheme.later (mem_inter.mp m).2)
  obtain ⟨cgs,x,y,h,k,ha,j⟩ := u.rows rfl z.ended r
  have actual := (z.actual g s t f q).1
  have ip := paid_entrance g.order z.input.consistent ha
  have op := paid_exit (sink:=d.sink) g.toLayout actual.limited.output actual.sent
  have ai := dualfee_price (mode:=mode) ip
  have ao := dualfee_price (mode:=mode) op
  have b := moderately j ai h.out_length ao k.out_length
  have w := unpack_scan (d:=d) (c:=c) (p:=p) (μ:=μ)
      (A:=A) (S:=S) (L:=L) (u:=(d.push A S L c μ p).first) (v:=result) z.trace
  refine ⟨(sourceBill result.log.length).join (x.join
    ((dualfee (preA c (L \ S)) (preB c (L \ S)) cgs).join
      (y.join (dualfee (postA c (L \ S)) (postB c (L \ S)) ans₀.final.tape.child.log)))),?_,?_⟩
  · refine ⟨union_subset (empty_subset _) b.known,?_,?_⟩
    · have n : (readMail p c S L result.log).length ≤ result.log.length := by
        rw [readMail,List.length_map];exact List.length_filter_le _ _
      have m := b.ticks
      simp only [loadB,measured,Journal.serial,Bill.join,sourceBill] at m ⊢
      omega
    simpa only [sourceBill,Bill.join,Nat.zero_add] using b.full
  intro lower b t
  rw [Bill.assoc,Bill.assoc,Bill.assoc,Bill.assoc]
  exact mount_test w (mount_test h (deliver_test (mount_test k
    (deliver_test t (by intro v;subst hit;exact k.out)))
    (by intro v;subst hit;exact h.out)))

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

