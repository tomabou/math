import FastLDMI.Blocking.Pipe.TransitRoot

/-! The entire suffix comparison forwards only public temporary values and charged ordinary period roots. -/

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

theorem Compare.transit (g : Deck.Good A S L c.H okay step)
    (h : Access c (L \ S) F) (ctx : Context A S L c φ ψ)
    (p : Compare A S L c step φ ψ s₀ q p₀)
    (u : Ready A S L c okay s₀) (j : Supplied A S L c φ s₀ q)
    (n : units q.tree ≤ s₀.spare.length)
    (s : Reportable c (L \ S) F s₀ courier)
    (a : SuppliedNames c φ s₀ q F p₀.paid) :
    Transit c (L \ S) F courier s₀ p₀.next (p₀.visits + part q.tree p₀.paid) := by
  cases p with
  | @skip _ _ _ tr w =>
    have d := (w.valid g u j.x j.y).notice j.x j.y tr
    have r := w.transit g u h s j.x.1 j.y.1 (h.includes a.x) (h.includes a.y)
      (fun _ n t => (a.before.cover _ n t).1)
    exact a.close h d r (Nat.add_le_add le_rfl ((show 1 ≤ 2 by decide).trans part_pos))
  | @flat _ _ _ tr l e w =>
    have d := (w.valid g u j.x j.y (j.flat e)).notice j.x j.y tr
    have r := w.transit g u h s j.x j.y (h.includes a.x) (h.includes a.y) (j.flat e)
      (fun _ n t => (a.before.cover _ n t).1)
    exact a.close h d r (Nat.add_le_add le_rfl ((show 1 ≤ 2 by decide).trans part_pos))
  | @win e μ k t₁ t₂ p π l f x d r =>
    have b := j.division f
    obtain ⟨y,t,m⟩ := b.open u ctx x
    have u₁ := room_one f n t
    have z := d.valid g ctx y m u₁
    have i := Initial.win u ctx b z t r
    have v : SuppliedNames c φ s₀ q F (insert k p.paid) := a.before
    have w : Transit c (L \ S) F courier (q.load s₀ e μ k) p.next (p.visits + part t₁ p.paid) :=
      d.transit g h ctx y m u₁ (s.write u (u.spare x) false)
        (v.active_first u x t (mem_insert_self ..) b.split.last.1 (subset_insert ..))
    have cost := part_left (R:=insert k p.paid) f (j.route.distinct ctx.scheme)
      (mem_insert_self ..) (subset_insert ..)
    refine a.close h i (w.move rfl) (Nat.add_le_add le_rfl
      ((Nat.le_succ _).trans (cost.trans (part_sub ?_))))
    exact Notice.exposed (p₀:=wonNotice A S L ψ k p π)
  | @cont e μ k t₁ t₂ p W v l f x d r o =>
    have b := j.division f
    obtain ⟨y,t,m⟩ := b.open u ctx x
    have u₁ := room_one f n t
    have z := d.valid g ctx y m u₁
    have pf := Report.toVerified z
    have i := Initial.next u ctx j b z t r
    have u₂ := room_two f n t pf.growth
    have y₂ := o.valid g ctx pf.post i u₂
    have cl := Initial.cont u ctx b z t r y₂
    have w : SuppliedNames c φ s₀ q F (insert k (p.paid ∪ v.paid)) := a.before
    have sub : p.paid ⊆ insert k (p.paid ∪ v.paid) := subset_union_left.trans (subset_insert ..)
    have w₁ : Transit c (L \ S) F courier (q.load s₀ e μ k) p.next (p.visits + part t₁ p.paid) :=
      d.transit g h ctx y m u₁ (s.write u (u.spare x) false)
        (w.active_first u x t (mem_insert_self ..) b.split.last.1 sub)
    have w₂ : Transit c (L \ S) F courier p.next v.next (v.visits + part t₂ v.paid) :=
      o.transit g h ctx pf.post i u₂ w₁.final
        (w.active_second ctx h b (t.chain pf.growth) (mem_insert_self ..)
          ((d.retired r).trans sub) (subset_union_right.trans (subset_insert ..)))
    have prog := pf.growth.progress.chain (Report.toVerified y₂).growth.progress
    have out := j.connect (p₀:=q.cont L k W p v) prog cl
    have back := (w₁.chain w₂).confirm (p₀:=q.cont L k W p v) (q₀:=(q.cont L k W p v).reply)
      cl.post (prog.sub (mem_insert_self e _)) (cl.growth.progress.sub (w.active (w.owns (k:=k)).1))
      (Eligible.fresh u (u.spare x)) (h.includes (w.owns (k:=k)).1)
    have cost := part_both f (j.route.distinct ctx.scheme) (mem_insert_self k _) sub
      (V:=v.paid) (subset_union_right.trans (subset_insert ..))
    apply a.close h out (back.move rfl)
    refine le_trans ?_ (Nat.add_le_add le_rfl (cost.trans (part_sub ?_)))
    · simp only [Notice.connect,Notice.confirm,Argument.cont];omega
    exact Notice.exposed (p₀:=(q.cont L k W p v).connect e (q.lender k))

end Memo
end
end FastLDMI.Blocking.Route.Pipe
