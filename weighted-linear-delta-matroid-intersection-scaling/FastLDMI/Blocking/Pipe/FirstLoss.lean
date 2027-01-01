import FastLDMI.Blocking.Pipe.FirstWin

/-! A failed first traversal transfers its remaining potential to the second traversal without a new name allowance. -/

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

theorem Opened.cont_cost (h : Function.Injective c.ord)
    (u : Ready A S L c okay s₀) (ctx : Context A S L c φ ψ)
    (j : Admitted A S L c φ s₀ j₀) (n : 0 < s₀.spare.length)
    (l : Clean c s₀ j₀.name (j₀.peer c)) (e : j₀.tree = .fork k t₁ t₂)
    (p : Opened A S L c okay φ ψ s₀ j₀ k t₁ p₁)
    (z : Stage s₀ (j₀.load A s₀ k) 1) (r : p₁.reply = .loss W)
    (v : t₁.visited ⊆ p₁.paid)
    (q : Issued A S L c okay φ p₁.next (laterJob A S L c φ j₀ k t₁ t₂ W) p₂)
    (x : Accounted c φ m (j₀.load A s₀ k) (initialJob A S L c φ ψ s₀ j₀ k t₁) p₁)
    (y : Accounted c φ m p₁.next (laterJob A S L c φ j₀ k t₁ t₂ W) p₂) :
    Accounted c φ m s₀ j₀ (j₀.seal S L c ψ
      (j₀.returnName A s₀ k (j₀.cont A L k W p₁ p₂))) := by
  intro F a
  have b := j.parts e
  have d := Opened.cont u ctx j b p z r q
  have f : Funded c φ s₀ j₀ F (insert k (p₁.paid ∪ p₂.paid)) :=
    a.sub ((Job.original (p₀:=j₀.cont A L k W p₁ p₂)).trans (Notice.exposed
      (p₀:=j₀.returnName A s₀ k (j₀.cont A L k W p₁ p₂))))
  have t := f.lend u ctx j l z d.roof
  have left := (Report.toVerified p).growth
  have right := (Report.toVerified q).growth
  have g : p₁.paid ⊆ insert k (p₁.paid ∪ p₂.paid) :=
    subset_union_left.trans (subset_insert ..)
  have w₁ : Limit c m (j₀.load A s₀ k) (j₀.account A s₀ k F) p₁ (part t₁ p₁.paid) :=
    x (f.initial h u n ctx j l t (mem_insert_self ..) b.split.last.1 g)
  have w₂ : Limit c m p₁.next (j₀.account A s₀ k F) p₂ (part t₂ p₂.paid) :=
    y (f.second h ctx j l b (t.stage left) (mem_insert_self ..) (v.trans g)
      (subset_union_right.trans (subset_insert ..)))
  have w := w₁.join (A:=A) (L:=L) (j₀:=j₀) (k:=k) r w₂
  have s := left.progress.chain right.progress
  have i := w.parent u n l f z d.post (t.active.trans s.sub)
  have o := j.returnName (p₀:=j₀.cont A L k W p₁ p₂) s d (fun _ h => Job.owed h)
  have cost := part_both e (j.route.count ctx.scheme j.lane)
    (mem_insert_self k _) g (V:=p₂.paid) (subset_union_right.trans (subset_insert ..))
  have small := (Nat.add_le_add le_rfl (show 1 ≤ 2 by decide)).trans cost
  refine (i.weaken (small.trans (part_sub ?_))).seal o.post (f.active.trans o.growth.progress.sub)
  exact (Job.original (p₀:=j₀.cont A L k W p₁ p₂)).trans
    (Notice.exposed (p₀:=j₀.returnName A s₀ k (j₀.cont A L k W p₁ p₂)))

end Memo
end
end FastLDMI.Blocking.Route.Pipe
