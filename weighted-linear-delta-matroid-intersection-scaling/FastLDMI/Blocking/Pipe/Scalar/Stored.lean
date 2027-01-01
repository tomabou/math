import FastLDMI.Blocking.Pipe.Scalar.PumpStep

/-! Each ordinary column is fetched at most once, and all request masks coincide with the abstract accounting. The pair list is bounded separately by the number of full marks. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}

variable {P₀ P₁ Q₀ Q₁ R₀ R₁ D : Type}
    {f₀ : P → P} {g₀ : Q → Q} {r₀ : R → J → Prop}
    {p : Driver I P Q R} {q : Driver I P Q J}
    {s : R} {y₀ : J} {xs us : List P} {ys zs : List Q}
    {win : Bool} {bill : Spool.Bill I}
    {a₀ a₁ : Assembly I P} {b₀ b₁ : Assembly I Q}

variable {μ : List X} {h₀ h₁ : Assembly I (Mail X I K)}
    {hs : List (Finset I)} {cap L₀ W : ℕ} {link : Memo.Link X I K}
    {v : Tower I Q J} {τ : Tower I P R}
    {F₀ F₁ : Finset I}

variable {cache cache' : Finset I} {r : R} {v₀ : Q} {d₀ : P}
    {e₀ : Pulse I Q} {code : Controller w p} {recpt : Receipt I K D Q}
    {hard : Bool} {a b c₀ cost fuel n₀ : ℕ}

structure Stored (C : Finset I) (b : Spool.Bill I) (q : Request I D) : Prop where
  domain : q.columns.toFinset = b.columns \ C
  simple : q.columns.Nodup
  pairs : q.pairs.length ≤ b.full

namespace Stored
variable {q₁ : Request I D}

theorem empty (C : Finset I) :
    Stored C .empty (Request.empty (D:=D)) := by
  constructor <;> simp [Request.empty,Bill.empty]

theorem take (h : Stored cache bill q₁) :
    Stored cache (Bill.tick.join bill) q₁ := by
  constructor
  · simpa [Bill.tick,Bill.join] using h.domain
  · exact h.simple
  · simpa [Bill.tick,Bill.join] using h.pairs

theorem add (h : Stored (e₀.bill.stock cache) bill q₁) :
    Stored cache (e₀.bill.join bill) (q₁.insert recpt cache e₀) := by
  constructor
  · rw [Request.insert]
    simp only [optPush_eq,List.toFinset_append,h.domain]
    rcases e₀ with ⟨m,t,b⟩
    cases t with
    | none => simp [unseen,Bill.stock,Pulse.bill,Bill.join]
    | some i =>
      by_cases z : i ∈ cache
      · ext j;simp [unseen,Bill.stock,Pulse.bill,Bill.join,z]
        by_cases e : j = i
        · subst j;simp [z]
        simp [e]
      ext j;simp [unseen,Bill.stock,Pulse.bill,Bill.join,z]
      by_cases e : j = i
      · subst j;simp [z]
      simp [e]
  · rw [Request.insert]
    have d := h.domain
    have s := h.simple
    rcases e₀ with ⟨m,t,b⟩
    cases t with
    | none => exact s
    | some i =>
      by_cases z : i ∈ cache
      · simpa [unseen,z,optPush] using s
      have g : i ∉ q₁.columns := by
        rw [← List.mem_toFinset,d]
        simp [Bill.stock,Pulse.bill]
      simpa [unseen,z,optPush] using (List.nodup_cons.mpr ⟨g,s⟩)
  · simp only [Request.insert,optPush_eq,List.length_append,Bill.join]
    exact Nat.add_le_add (recpt.count e₀) h.pairs

theorem bound (h : Stored cache bill q₁) :
    q₁.size ≤ bill.full + (bill.columns \ cache).card := by
  rw [←h.domain,List.toFinset_card_of_nodup h.simple]
  rw [Request.size,Nat.add_comm _ q₁.pairs.length]
  exact Nat.add_le_add_right h.pairs _

theorem gas (h : Stored cache bill q₁) (L : ℕ) :
    bill.ticks + L*q₁.size ≤ bill.gas L cache :=
  Nat.add_le_add_left (Nat.mul_le_mul_left L h.bound) _

end Stored

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
