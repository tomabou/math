import FastLDMI.Blocking.Pipe.Tier.NovelLeaves

/-! A root fork with no further splits cannot introduce an outgoing pair unless it consumes a local name. -/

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
open Lane

omit [Fintype I] in
theorem single (h : t₀ = .fork k t₁ t₂) (l : t₀.splits ≤ 1) :
    t₁ = .leaf ∧ t₂ = .leaf := by
  rw [h,Tree.splits] at l
  constructor
  · cases t₁
    · rfl
    rw [Tree.splits] at l; omega
  cases t₂
  · rfl
  rw [Tree.splits] at l; omega

theorem fork_budget
    (g : Deck.Good A S L c.H ok (logged sink))
    (h : Access c (L \ S) F) (ctx : Context A S L c φ ψ)
    (u : Ready A S L c ok s₀)
    (j : Supplied A S L c φ s₀ q)
    (n : units q.tree ≤ s₀.spare.length)
    (pool : Pool c (L \ S) O F)
    (f : q.tree = .fork k t₁ t₂) (x : s₀.spare = e :: μ)
    (d : Visit A S L c (logged sink) φ ψ (q.load s₀ e μ k)
      (q.first (L \ S) φ ψ e k t₁) p₁)
    (l : p₁.reply = .loss W)
    (o : Visit A S L c (logged sink) φ ψ p₁.next
      (q.second (L \ S) φ k t₁ t₂ W) p₂)
    (a : SuppliedNames c φ s₀ q F (insert k (p₁.paid ∪ p₂.paid)))
    (d₂ : (q.seal S L ψ ((q.cont L k W p₁ p₂).connect e (q.lender k))).reply = .loss V)
    (m : q.tree.splits ≤ 1)
    (v : c.available s₀ O ⊆ c.available
      (q.seal S L ψ ((q.cont L k W p₁ p₂).connect e (q.lender k))).next O) :
    expense r p₂.next ≤ expense r s₀ := by
  have b := j.division f
  obtain ⟨y,t,z⟩ := b.open u ctx x
  have u₁ := room_one f n t
  have e₁ := d.valid g ctx y z u₁
  have pf := Report.toVerified e₁
  have i := Initial.next u ctx j b e₁ t l
  have u₂ := room_two f n t pf.growth
  have e₂ := Report.toVerified (o.valid g ctx pf.post i u₂)
  have sub : p₁.paid ⊆ insert k (p₁.paid ∪ p₂.paid) := subset_union_left.trans (subset_insert ..)
  have a₁ := a.active_first (ψ:=ψ) (t₁:=t₁) u x t (mem_insert_self ..) b.split.last.1 sub
  have a₂ := a.active_second (W:=W) ctx h b (t.chain pf.growth) (mem_insert_self ..)
    ((d.retired l).trans sub) (subset_union_right.trans (subset_insert ..))
  have c₀ := pool.has.trans a.active
  have c₁ := c₀.trans t.progress.sub
  have c₂ := c₁.trans pf.growth.progress.sub
  have c₃ := c₂.trans e₂.growth.progress.sub
  have st := connect_stage (S:=S) (L:=L) (ψ:=ψ) (q:=q) (p₁:=p₁) (p₂:=p₂)
    (k:=k) (e:=e) (W:=W) (a₁:=q.lender k)
  have v₂ := v.trans (st.available e₂.post c₃)
  have v₁ := v₂.trans (e₂.growth.available pf.post c₂)
  obtain ⟨t₁,t₂⟩ := single f m
  obtain ⟨_,l'⟩ := connect_loss d₂
  exact (leaf_budget g pf.post i a₂ pool o t₂ l'
    (((t.chain pf.growth).available u c₀).trans v₂)).trans
    (leaf_budget (s₀:=q.load s₀ e μ k) g y z a₁ pool d t₁ l ((t.available u c₀).trans v₁))

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

