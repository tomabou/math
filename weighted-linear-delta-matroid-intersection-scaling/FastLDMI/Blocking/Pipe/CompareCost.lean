import FastLDMI.Blocking.Pipe.RootCredit

/-! Exact DP2 name and search bounds for the complete second pass on a single scheduled comparison. -/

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

theorem Compare.part_limit (g : Deck.Good A S L c.H okay step)
    (meter : Deck.Meters step okay m) (h : Function.Injective c.ord)
    (ctx : Context A S L c φ ψ) (p : Compare A S L c step φ ψ s₀ q p₀)
    (u : Ready A S L c okay s₀) (j : Supplied A S L c φ s₀ q)
    (n : units q.tree ≤ s₀.spare.length)
    (a : SuppliedNames c φ s₀ q F p₀.paid) :
    Limit c m s₀ F p₀ (part q.tree p₀.paid) := by
  cases p with
  | skip w =>
    have d := w.valid g u j.x j.y
    have r := w.limit (a₃:=q.b) g meter h u a.x a.y a.before.toRich
    exact (r.weaken ((show 1 ≤ 2 by decide).trans part_pos)).seal d.post (a.active.trans d.growth.progress.sub)
  | flat l e w =>
    have d := w.valid g u j.x j.y (j.flat e)
    have r := w.limit (a₃:=q.b) g meter h u a.x a.y a.before.toRich l j.x j.y (j.flat e)
    exact (r.weaken ((show 1 ≤ 2 by decide).trans part_pos)).seal d.post (a.active.trans d.growth.progress.sub)
  | win l e x d r =>
    have b := j.division e
    obtain ⟨y,t,f⟩ := b.open u ctx x
    have u₁ := room_one e n t
    have z := d.valid g ctx y f u₁
    exact Initial.win_cost u ctx j l e x z t r (d.accounted g meter h ctx y f u₁) a.before
  | cont l e x d r v =>
    have b := j.division e
    obtain ⟨y,t,f⟩ := b.open u ctx x
    have u₁ := room_one e n t
    have z := d.valid g ctx y f u₁
    have o := Report.toVerified z
    have s := Initial.next u ctx j b z t r
    have u₂ := room_two e n t o.growth
    have w := v.valid g ctx o.post s u₂
    exact Initial.cont_cost u ctx j l e x z t r (d.retired r) w
      (d.accounted g meter h ctx y f u₁) (v.accounted g meter h ctx o.post s u₂) a.before

theorem Compare.limit (g : Deck.Good A S L c.H okay step)
    (meter : Deck.Meters step okay m) (h : Function.Injective c.ord)
    (ctx : Context A S L c φ ψ) (p : Compare A S L c step φ ψ s₀ q p₀)
    (u : Ready A S L c okay s₀) (j : Supplied A S L c φ s₀ q)
    (n : units q.tree ≤ s₀.spare.length)
    (a : SuppliedNames c φ s₀ q F p₀.paid) :
    Limit c m s₀ F p₀ (units q.tree) :=
  (p.part_limit g meter h ctx u j n a).weaken part_le

theorem Compare.retired (p : Compare A S L c step φ ψ s₀ q p₀)
    (e : p₀.reply = .loss W) : q.tree.visited ⊆ p₀.paid := by
  cases p <;> exact Notice.lost e

end Memo
end
end FastLDMI.Blocking.Route.Pipe
