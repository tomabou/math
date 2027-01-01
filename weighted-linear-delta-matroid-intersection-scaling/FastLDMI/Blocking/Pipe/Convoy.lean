import FastLDMI.Blocking.Pipe.CarrierLoad

/-! A complete sequence of seven-channel slabs. Actual throughput, traversed stage certificates, paid ordinary columns and streaming execution share the same chronological transcript. -/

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

variable {j : Packet I X K} {z₀ z₁ : X → X}
    {sl : Lane I K} {tree : Lane.Tree I}

open Spool
namespace Conveyor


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

def freight (v : Census) := 5*loadB v + 2*v.sent

theorem convoy_rows (g : Cascade A S c μ p cap L hs d)
    (e : Feed A S L U c μ quota width d qend R hit)
    (h : 2 * U.card + width + hs.length ≤ quota) (z : quota ≤ cap)
    (mode : Bool) :
    ∃ loads a, Traversed A S c μ p cap L U width hs d qend R hit loads ∧
      Counted quota U hs loads ∧ Test (convoy mode A S c μ p L hs) qend.log hit a ∧
      Moderated mode U a ((loads.map freight).sum + 2*qend.serial)
        (loads.map Census.retained).sum := by
  induction g generalizing U width R hit with
  | bottom h₀ =>
    obtain ⟨ms,t⟩ := e.history.transcript Journal.serial
    have y : qend.log = ms := t.log
    subst ms
    exact ⟨_,_,.bottom t,by simp [Counted],terminal_rows t,empty_subset _,
      by simp [sourceBill,Journal.serial],by simp [sourceBill]⟩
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
    obtain ⟨loads,b,k,u₁,l₁,c₁⟩ := ih back (grown_le h)
    obtain ⟨b₀,m₀,p₀⟩ := carrier_rows m v g.sound u.active u.paid (l.trans z) mode
    have p := m₀.add c₁ sdiff_subset
    refine ⟨_,_,.push m k,u₁.cons r,p₀ l₁,p.known,?_,p.full⟩
    have v := p.ticks
    simp only [List.map_cons,List.sum_cons,freight,measured] at v ⊢
    omega

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
