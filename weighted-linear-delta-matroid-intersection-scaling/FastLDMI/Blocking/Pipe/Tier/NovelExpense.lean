import FastLDMI.Blocking.Pipe.Tier.NovelPush

/-! At most one fresh outgoing pair can be attributed to a root flat. For a nonzero slope the new anchor must already be paid for. -/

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
open Conveyor

def expense (r : Reader I X) (s : Tape X I K (Journal X Y I K)) :=
  r.amount s.listed s.child.log

@[simp]
theorem start_expense : expense r (j.start s₀) = expense r s₀ := by
  rw [expense,Packet.static.1,Packet.static.2.1];rfl

theorem no_anchor
    (v : Submit c L (logged sink) s₀ tag a₁ e s₁ ans R tr)
    (m : e ∈ s₀.listed) : expense r s₁ ≤ expense r s₀ := by
  unfold expense
  rw [v.unchanged]
  cases v with
  | run p =>
    cases ans <;> exact against p m

theorem load_anchor :
    (c.load s₀ a₁ a₂ e μ).listed = insert e s₀.listed ∧
    (c.load s₀ a₁ a₂ e μ).child = s₀.child := by
  unfold Machine.load
  split <;> exact ⟨rfl,rfl⟩

theorem one_anchor
    (v : Submit c L (logged sink) (c.load s₀ a₁ a₂ e μ) none a₁ e s₁ none R tr) :
    expense r s₁ ≤ expense r s₀ + 1 := by
  obtain ⟨m,n⟩ := load_anchor (c:=c) (s₀:=s₀) (a₁:=a₁) (a₂:=a₂) (e:=e) (μ:=μ)
  apply (no_anchor v (m.symm ▸ mem_insert_self ..)).trans
  rw [expense,m,n,expense]
  have h := Reader.fund (r:=r) (ms:=s₀.child.log) (subset_insert e s₀.listed)
  have j := card_insert_le e s₀.listed
  omega

theorem anchor_budget
    (g : Deck.Good A S L c.H ok (logged sink))
    (u : Ready A S L c ok s₀)
    (l : Names s₀.book a₁ x) (t : Names s₀.book a₂ y)
    (z : Flat c.H x y) (q : First c.row c.H x y)
    (v : Prepare c L (logged sink) s₀ a₁ a₂ s₁ none R tr)
    (f : r.L = L \ c.H)
    (a : Required c O R) (b : O ⊆ s₀.book.used)
    (h : c.available s₀ O ⊆ c.available s₁ O) :
    expense r s₁ + fee c s₀ a₁ a₂ ≤ expense r s₀ + 1 := by
  cases v with
  | stop z => exact Nat.add_le_add_left fee_one _
  | @lift e μ s _ _ _ x n p =>
    by_cases k : slope c.row c.H (s₀.book.val a₁) (s₀.book.val a₂) = 0
    · simp only [Conveyor.fee,k,ne_eq,not_true_eq_false,decide_false,Bool.toNat_false,Nat.add_zero]
      exact one_anchor (s₁:=s) p
    obtain ⟨d,w,_⟩ := u.load l t z q x n
    obtain ⟨j,y⟩ := load_anchor (c:=c) (s₀:=s₀) (a₁:=a₁) (a₂:=a₂) (e:=e) (μ:=μ)
    have m := cleared g d p j f (launch_scan u l.1 n k) a (b.trans w.progress.sub)
      ((w.available u b).trans h)
    change expense r s + _ ≤ _
    rw [expense,p.unchanged,j]
    rw [y] at m
    exact Nat.add_le_add m fee_one

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

