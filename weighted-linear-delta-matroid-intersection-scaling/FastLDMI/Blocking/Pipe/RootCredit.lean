import FastLDMI.Blocking.Pipe.Spend

/-! Summation at the outer split, including the returned ticket of the disappearing residual. -/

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

theorem Initial.win_cost (u : Ready A S L c okay s₀) (ctx : Context A S L c φ ψ)
    (j : Supplied A S L c φ s₀ q)
    (l : Clean c s₀ q.a q.b) (d : q.tree = .fork k t₁ t₂) (n : s₀.spare = e :: μ)
    (p : Initial A S L c okay φ ψ s₀ q e μ k t₁ p₁)
    (z : Stage s₀ (q.load s₀ e μ k) 1) (r : p₁.reply = .win plan)
    (x : Accounted c φ m (q.load s₀ e μ k) (q.first (L \ S) φ ψ e k t₁) p₁)
    (a : SuppliedNames c φ s₀ q F (insert k p₁.paid)) :
    Limit c m s₀ F (q.seal S L ψ (wonNotice A S L ψ k p₁ plan))
      (part q.tree (q.seal S L ψ (wonNotice A S L ψ k p₁ plan)).paid) := by
  have b := j.division d
  have y := Initial.win u ctx b p z r
  have v : Limit c m (q.load s₀ e μ k) (loan F (q.lender k) e) p₁ (part t₁ p₁.paid) :=
    x (a.first u ctx l n z (mem_insert_self ..) b.split.last.1 (subset_insert ..))
  have w := v.won (A:=A) (S:=S) (L:=L) (ψ:=ψ) (i:=k) r
  have i := w.reclaim u z rfl a.active a.owns.1 (u.spare n) l.lender (fun _ v => by contradiction)
  have cost := part_left (R:=insert k p₁.paid) d (j.route.distinct ctx.scheme)
    (mem_insert_self ..) (subset_insert ..)
  refine (i.weaken (cost.trans (part_sub ?_))).seal y.post (a.active.trans y.growth.progress.sub)
  exact Notice.exposed (p₀:=wonNotice A S L ψ k p₁ plan)

theorem Initial.cont_cost (u : Ready A S L c okay s₀) (ctx : Context A S L c φ ψ)
    (j : Supplied A S L c φ s₀ q)
    (l : Clean c s₀ q.a q.b) (d : q.tree = .fork k t₁ t₂) (n : s₀.spare = e :: μ)
    (p : Initial A S L c okay φ ψ s₀ q e μ k t₁ p₁)
    (z : Stage s₀ (q.load s₀ e μ k) 1) (r : p₁.reply = .loss W)
    (v : t₁.visited ⊆ p₁.paid)
    (f : Issued A S L c okay φ p₁.next (q.second (L \ S) φ k t₁ t₂ W) p₂)
    (x : Accounted c φ m (q.load s₀ e μ k) (q.first (L \ S) φ ψ e k t₁) p₁)
    (y : Accounted c φ m p₁.next (q.second (L \ S) φ k t₁ t₂ W) p₂)
    (a : SuppliedNames c φ s₀ q F (insert k (p₁.paid ∪ p₂.paid))) :
    Limit c m s₀ F (q.seal S L ψ ((q.cont L k W p₁ p₂).connect e (q.lender k)))
      (part q.tree (q.seal S L ψ ((q.cont L k W p₁ p₂).connect e (q.lender k))).paid) := by
  have b := j.division d
  have i := Initial.cont u ctx b p z r f
  have left := (Report.toVerified p).growth
  have right := (Report.toVerified f).growth
  have g : p₁.paid ⊆ insert k (p₁.paid ∪ p₂.paid) :=
    subset_union_left.trans (subset_insert ..)
  have t := a.extend u ctx l z
  have o₁ : Limit c m (q.load s₀ e μ k) (loan F (q.lender k) e) p₁ (part t₁ p₁.paid) :=
    x (a.first u ctx l n z (mem_insert_self ..) b.split.last.1 g)
  have o₂ : Limit c m p₁.next (loan F (q.lender k) e) p₂ (part t₂ p₂.paid) :=
    y (a.second ctx l b (t.stage left) (mem_insert_self ..) (v.trans g)
      (subset_union_right.trans (subset_insert ..)))
  have w := o₁.both (q:=q) (L:=L) (k:=k) r o₂
  have s := left.progress.chain right.progress
  have o := j.connect (p₀:=q.cont L k W p₁ p₂) s i
  have c := w.connect (a₁:=e) (a₂:=q.lender k) i.post (t.active.trans s.sub)
  have h := c.reclaim u z rfl a.active a.owns.1 (u.spare n) l.lender
    (fun _ x => Notice.connect_key x)
  have cost := part_both d (j.route.distinct ctx.scheme)
    (mem_insert_self k _) g (V:=p₂.paid) (subset_union_right.trans (subset_insert ..))
  have small := (Nat.add_le_add le_rfl (show 1 ≤ 2 by decide)).trans cost
  refine (h.weaken (small.trans (part_sub ?_))).seal o.post (a.active.trans o.growth.progress.sub)
  exact Notice.exposed (p₀:=(q.cont L k W p₁ p₂).connect e (q.lender k))

end Memo
end
end FastLDMI.Blocking.Route.Pipe
