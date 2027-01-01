import FastLDMI.Blocking.Pipe.Tier.LiteLoom
import FastLDMI.Blocking.Pipe.Tier.NovelTraffic

/-! Mark every terminal test. The terminal service receives at most the common serial budget, independent of the number of upstream stages. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {μ : List X} {p : Ports X} {hs : List (Finset I)} {q : Memo.Link X I K}
    {D : Type} {asks : List (Bid D I K)} {out : Ending D q}
    {R : Finset I} {hit : Bool} {cap width quota : ℕ} {σ : ℕ → X}
    {x₀ y₀ : Spool.Bill I} {r : q.Queue} {z : ℕ}

open Memo.Novel
variable {d : Memo.Link X I K} {qend : d.Queue} {budget : ℕ}

theorem laden (g : Cascade A S c μ p cap L hs d)
    (e : Feed A S L U c μ quota width d qend R hit)
    (h : 2 * U.card + width + hs.length ≤ quota) (z : quota ≤ cap)
    (value : Boundary c p S L U hs A d qend budget) :
    ∃ loads a n, Traversed A S c μ p cap L U width hs d qend R hit loads ∧
      Counted quota U hs loads ∧ Test (convoy true A S c μ p L hs) qend.log hit a ∧
      Moderated true U a ((loads.map freight).sum + 2*qend.serial)
        (loads.map Census.retained).sum ∧
      a.full ≤ budget + 130*U.card + 100*hs.length ∧
      Test (loaded true A S c μ p L hs) qend.log hit (markTime a n) ∧
      n ≤ serialBudget quota := by
  induction g generalizing U width R hit budget with
  | bottom h₀ =>
    obtain ⟨ms,t⟩ := e.history.transcript Journal.serial
    have y : qend.log = ms := t.log
    subst ms
    exact ⟨_,_,_,.bottom t,by simp [Counted],terminal_rows t,⟨empty_subset _,
      by simp [sourceBill,Journal.serial],by simp [sourceBill]⟩,by simp [sourceBill],charged_row t,e.length⟩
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
    obtain ⟨loads,b,n,t,u₁,l₁,c₁,b₁,d₁,d₂⟩ := ih back (grown_le h) B
    obtain ⟨b₀,m₀,p₀⟩ := light_carrier m v g.sound u.active u.paid (l.trans z) v₁
    have P := m₀.add c₁ sdiff_subset
    refine ⟨_,_,n,.push m t,u₁.cons r,p₀ l₁,⟨P.known,?_,?_⟩,?_,?_,d₂⟩
    · have z := P.ticks
      simp only [List.map_cons,List.sum_cons,freight,measured] at z ⊢
      omega
    · exact P.full.trans (Nat.add_le_add_right a₁ _)
    · have fee : b₀.full ≤ k := m₀.full
      have z := card_sdiff_add_card_inter U H
      change k + y ≤ budget + 130 * (U ∩ H).card + 100 at G
      rw [List.length_cons]
      change b₀.full + b.full ≤ _
      omega
    rw [←markTime_join,loaded]
    exact p₀ d₁

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

