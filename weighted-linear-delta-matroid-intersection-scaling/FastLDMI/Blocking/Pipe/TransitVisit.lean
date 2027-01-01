import FastLDMI.Blocking.Pipe.TransitEnd

/-! A full interior replay only forwards available columns. Its request count is bounded by the posted visits and traversal size. -/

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

theorem Visit.transit (g : Deck.Good A S L c.H okay step)
    (h : Access c (L \ S) F) (ctx : Context A S L c φ ψ)
    (p : Visit A S L c step φ ψ s₀ j₀ p₀)
    (u : Ready A S L c okay s₀) (j : Admitted A S L c φ s₀ j₀)
    (n : units j₀.tree ≤ s₀.spare.length)
    (s : Reportable c (L \ S) F s₀ courier)
    (a : ActiveJob c (L \ S) φ s₀ j₀ F p₀.paid) :
    Through c (L \ S) F courier s₀ j₀ p₀ := by
  induction p with
  | skip w =>
    have d := j.bypass g u w
    have r := w.transit g u h s j.name.1 (j.peer u).1 a.left (h.includes a.right)
      (fun _ n v => (a.before.cover _ n v).1)
    exact a.close h u j d r (Nat.add_le_add le_rfl ((show 1 ≤ 2 by decide).trans part_pos))
  | empty _ _ z =>
    exact a.close h u j (j.empty u z) (n₁:=0) ⟨s,le_rfl⟩ (Nat.zero_le _)
  | @flat t b e μ v o R tr q f z l w =>
    obtain ⟨k,d,x⟩ := j.wipe u z l
    have y := d.names (j.peer u)
    have i := j.returned g u f z l w
    have r := w.transit g k h (s.write u (u.spare l) false) x y
      (Eligible.fresh u (u.spare l)) (h.includes a.right) (j.flat f)
      (fun _ n v => (a.before.cover _ n v).1)
    exact a.close h u j i (r.move rfl) (Nat.add_le_add le_rfl ((show 1 ≤ 2 by decide).trans part_pos))
  | @win t b k t₁ t₂ p π l e x r ih =>
    have d := j.parts e
    have m := (units_pos _).trans_le n
    obtain ⟨v,z,f⟩ := j.open u ctx d m
    have u₁ := room_first e n z
    have y := Opened.win u ctx j d (x.valid g ctx v f u₁) z r
    have q : ActiveJob c (L \ S) φ t b F (insert k p.paid) := a.before
    obtain ⟨w,k₀⟩ := s.start (j₀:=b) (k:=k) u m
    have i : Transit c (L \ S) F courier (b.load A t k) p.next (p.visits + part t₁ p.paid) :=
      ih v f u₁ w (q.initial h u m z (mem_insert_self ..) d.split.last.1 (subset_insert ..))
    have cost := part_left (R:=insert k p.paid) e (j.route.count ctx.scheme j.lane)
      (mem_insert_self ..) (subset_insert ..)
    refine a.close h u j y (i.move k₀) (Nat.add_le_add le_rfl
      ((Nat.le_succ _).trans (cost.trans (part_sub ?_))))
    exact Notice.exposed (p₀:=wonNotice A S L ψ k p π)
  | @cont t b k t₁ t₂ p W q l e x r y ih jh =>
    have d := j.parts e
    have m := (units_pos _).trans_le n
    obtain ⟨v,z,f⟩ := j.open u ctx d m
    have u₁ := room_first e n z
    have o := x.valid g ctx v f u₁
    have f₀ := Report.toVerified o
    have a₀ := Opened.next u ctx j d o z r
    have u₂ := room_second e n z f₀.growth
    have z₀ := y.valid g ctx f₀.post a₀ u₂
    have i := Opened.cont u ctx j d o z r z₀
    have a₁ : ActiveJob c (L \ S) φ t b F (insert k (p.paid ∪ q.paid)) :=
      a.before.sub (Job.original (p₀:=b.cont A L k W p q))
    have n₁ : p.paid ⊆ insert k (p.paid ∪ q.paid) := subset_union_left.trans (subset_insert ..)
    obtain ⟨w,k₀⟩ := s.start (j₀:=b) (k:=k) u m
    have w₁ : Transit c (L \ S) F courier (b.load A t k) p.next (p.visits + part t₁ p.paid) :=
      ih v f u₁ w (a₁.initial h u m z (mem_insert_self ..) d.split.last.1 n₁)
    have w₂ : Transit c (L \ S) F courier p.next q.next (q.visits + part t₂ q.paid) :=
      jh f₀.post a₀ u₂ w₁.final (a₁.second h ctx j d (z.chain f₀.growth)
        (mem_insert_self ..) ((x.retired r).trans n₁) (subset_union_right.trans (subset_insert ..)))
    have progress := f₀.growth.progress.chain (Report.toVerified z₀).growth.progress
    have out := j.returnName (p₀:=b.cont A L k W p q) progress i (fun _ h => Job.owed h)
    have back := ((w₁.chain w₂).move k₀).recover (p₀:=b.cont A L k W p q) u m j a i progress
    apply a.close h u j out back
    rw [Job.sameVisits]
    have cost := part_both e (j.route.count ctx.scheme j.lane) (mem_insert_self k _) n₁
      (V:=q.paid) (subset_union_right.trans (subset_insert ..))
    refine le_trans ?_ (Nat.add_le_add le_rfl (cost.trans (part_sub ?_)))
    · simp only [Job.cont];omega
    exact (Job.original (p₀:=b.cont A L k W p q)).trans
      (Notice.exposed (p₀:=b.returnName A t k (b.cont A L k W p q)))

end Memo
end
end FastLDMI.Blocking.Route.Pipe
