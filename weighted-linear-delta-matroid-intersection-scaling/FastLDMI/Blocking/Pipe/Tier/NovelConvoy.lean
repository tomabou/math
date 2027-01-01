import FastLDMI.Blocking.Pipe.Tier.NovelCarrier

/-! The credits telescope across the cascade. The extra full-width work is linear in the initial width, native names and depth. -/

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


theorem light_convoy (g : Cascade A S c μ p cap L hs d)
    (e : Feed A S L U c μ quota width d qend R hit)
    (h : 2 * U.card + width + hs.length ≤ quota) (z : quota ≤ cap)
    (value : Boundary c p S L U hs A d qend budget) :
    ∃ loads a, Traversed A S c μ p cap L U width hs d qend R hit loads ∧
      Counted quota U hs loads ∧ Test (convoy true A S c μ p L hs) qend.log hit a ∧
      Moderated true U a ((loads.map freight).sum + 2*qend.serial)
        (loads.map Census.retained).sum ∧
      a.full ≤ budget + 130*U.card + 100*hs.length := by
  induction g generalizing U width R hit budget with
  | bottom h₀ =>
    obtain ⟨ms,t⟩ := e.history.transcript Journal.serial
    have y : qend.log = ms := t.log
    subst ms
    exact ⟨_,_,.bottom t,by simp [Counted],terminal_rows t,⟨empty_subset _,
      by simp [sourceBill,Journal.serial],by simp [sourceBill]⟩,by simp [sourceBill]⟩
  | @push L H hs d v w g ih =>
    rw [List.length_cons] at h
    have l : 2 * U.card + width ≤ quota := by omega
    have u := e.congr (c':=c.slab H) rfl rfl
    obtain ⟨ys,a,m⟩ := (u.extend z).ship v w g.sound (l.trans z)
    have r := m.limit v g.sound u l z
    have t := (m.down v g.sound u.active u.paid (l.trans z)).congr (c':=c) rfl rfl
    have back : Feed A S (L \ H) (U \ H) c μ quota (grown U H width) d
        a.final.tape.child a.paid hit :=
      ⟨t.active,t.paid,t.history,t.contract,t.labels,r.1.2.2.2.2⟩
    obtain ⟨k,a₁,v₁,y,B,G⟩ := sender (hs:=hs) v w g.sound (u.extend z) value m (l.trans z)
    obtain ⟨loads,b,t,u₁,l₁,c₁,b₁⟩ := ih back (grown_le h) B
    obtain ⟨b₀,m₀,p₀⟩ := light_carrier m v g.sound u.active u.paid (l.trans z) v₁
    have P := m₀.add c₁ sdiff_subset
    refine ⟨_,_,.push m t,u₁.cons r,p₀ l₁,⟨P.known,?_,?_⟩,?_⟩
    · have z := P.ticks
      simp only [List.map_cons,List.sum_cons,freight,measured] at z ⊢
      omega
    · exact P.full.trans (Nat.add_le_add_right a₁ _)
    have fee : b₀.full ≤ k := m₀.full
    have z := card_sdiff_add_card_inter U H
    change k + y ≤ budget + 130 * (U ∩ H).card + 100 at G
    rw [List.length_cons]
    change b₀.full + b.full ≤ _
    omega

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

