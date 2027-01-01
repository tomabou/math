import FastLDMI.Numeric.Dispatch.Core

/-!
# A search followed by numerical normalization

In the upper range the command is a complete marked batch. In a lower
range only a single two-terminal search is made. A failed search returns
a stopped chart. The dispatcher will detect this case from the live counts.
-/

open Finset LDMI LDMI.Check

namespace FastLDMI.Numeric.Dispatch.Engine

open Scaling Machine

variable {I K X : Type} {t m : ℕ} (E : Engine t m I K X)

def flagged [DecidableEq I] (z : Zone) (x : Node t m X) :=
  z.high = true → Chart.Seen (E.face x).marks (E.face x).origin

def searchRequest (z : Zone) : Request (Fin t) (Fin m) :=
  if z.high then .batch else .consume z.marked

def searchClock (z : Zone) (p : ℕ) : Clock :=
  Clock.fields 2 1 2 + Clock.call (searchRequest (t:=t) (m:=m) z) p

inductive Search (z : Zone) : Node t m X → Node t m X → Clock → Prop where
  | go {x y p v a}
      (run : E.call x (searchRequest z) y p)
      (norm : E.Align ⟨x.tree,y⟩ v a) :
      Search z x v (searchClock (t:=t) (m:=m) z p + a)

variable {E} {z : Zone} {x y u : Node t m X} {a c : Clock}

theorem Search.unique (det : Deterministic E.op)
    (p : E.Search z x y a) (q : E.Search z x u c) :
    y = u ∧ a = c := by
  cases p with
  | go h k =>
    cases q with
    | go g l =>
      obtain ⟨rfl,rfl⟩ := E.functional _ det h g
      obtain ⟨rfl,rfl⟩ := k.unique det l
      exact ⟨rfl,rfl⟩

variable [Fintype I] [DecidableEq I] [Field K]
    {A : Mat (Axes (Fin t) I) K} {b : I → ℤ}

structure Receipt (E : Engine t m I K X) (b : I → ℤ) (z : Zone)
    (x y : Node t m X) (q : Bill) (r : Report) : Prop where
  events : Snapshot.Interval b (E.snap x) (E.snap y) q
  fixed : q.rent = 0
  billed : q.up + q.down ≤ Fintype.card I
  kept : y.tree.verts ⊆ x.tree.verts
  flags : E.flagged z y
  stopped : z.high = true ∨ (E.live y).card = (E.live x).card → (E.face y).chart.stopped
  failed : z.high = false → (E.live y).card = (E.live x).card → (E.face x).chart.stopped
  batch : z.high = true → Face.Marked E.data (E.face x) start (E.face y) r
  flips : z.high = true → q.up + q.down = r.flips

theorem Receipt.live {q r} (p : E.Receipt b z x y q r) : E.live y ⊆ E.live x :=
  p.events.counts.1

theorem Receipt.align {q r} (p : E.Receipt b z x y q r)
    (eq : E.face u = E.face y)
    (norm : y.tree.Normalized u.tree (E.live y) (List.finRange m)) :
    E.Receipt b z x u q r := by
  have snapshot : E.snap u = E.snap y := by
    rw [snap,snap,eq]
    exact Face.snap_eq norm.kept.equiv
  have live : E.live u = E.live y := by rw [Engine.live,Engine.live,eq]
  refine ⟨by rw [snapshot]; exact p.events,p.fixed,p.billed,norm.kept.subset.trans p.kept,
    ?_,?_,?_,?_,p.flips⟩
  · rw [flagged,eq]
    exact p.flags
  · rw [live,eq]
    exact p.stopped
  · rw [live]
    exact p.failed
  · rw [eq]
    exact p.batch

theorem System.raw_search (s : E.System A b) (g : E.Good x A b) (flags : E.flagged z x) :
    ∃ y p q r, E.call x (searchRequest z) y p ∧
      E.Good ⟨x.tree,y⟩ A b ∧ E.Receipt b z x ⟨x.tree,y⟩ q r := by
  unfold searchRequest
  split
  next high =>
    have seen := flags high
    obtain ⟨y,p,h,k,r,tr⟩ := s.logic.batch g.stored g.valid seen
    obtain ⟨v,f⟩ := g.valid.marked seen tr
    obtain ⟨q,zq,fix,flip⟩ := g.valid.batch_bill seen tr
    have batch := tr.batch s.four
    obtain ⟨_,d,_,_,flips⟩ := batch.total s.layout g.valid.lower.nonneg
    have bound := card_le_univ d
    exact ⟨y,p,q,r,h,⟨k,v⟩,zq,fix,by omega,Subset.rfl,fun _ => f,
      fun _ => batch.ended,by simp [high],fun _ => tr,fun _ => flip⟩
  next low =>
    obtain ⟨y,p,h,k,op⟩ := s.logic.consume g.stored g.valid z.marked
    obtain ⟨q,zq,fix,bound,_⟩ := g.valid.consume_bill op
    refine ⟨y,p,q,stop 0,h,⟨k,?_⟩,zq,fix,bound,Subset.rfl,fun h => False.elim (low h),
      ?_,?_,fun h => False.elim (low h),fun h => False.elim (low h)⟩
    · change Valid A b _ (E.views.face y)
      rcases op with ⟨_,e⟩|⟨_,_,_,_,h,_,_,_,e⟩
      · rw [e]; exact g.valid
      · rw [e]; exact (g.valid.pivot h).watch _
    · intro hn
      have same := hn.resolve_left low
      change (E.views.face y).chart.stopped
      change (E.views.face y).chart.live.card = (E.live x).card at same
      rcases op with ⟨ok,e⟩|⟨_,t,_,_,step,two,_,_,e⟩
      · rw [e]; exact ok
      · rw [e] at same
        change ((E.live x) \ t).card = (E.live x).card at same
        have sub : t ⊆ E.live x := step.chosen.1.1
        have := card_le_card sub
        rw [card_sdiff_of_subset sub] at same
        omega
    · intro _ same
      change (E.views.face y).chart.live.card = (E.live x).card at same
      rcases op with ⟨ok,_⟩|⟨_,t,_,_,step,two,_,_,e⟩
      · exact ok
      · rw [e] at same
        change ((E.live x) \ t).card = (E.live x).card at same
        have sub : t ⊆ E.live x := step.chosen.1.1
        have := card_le_card sub
        rw [card_sdiff_of_subset sub] at same
        omega

theorem System.search (s : E.System A b) (g : E.Good x A b) (flags : E.flagged z x) :
    ∃ y a q r, E.Search z x y a ∧ E.Normal y A b ∧ E.Receipt b z x y q r := by
  obtain ⟨u,p,q,r,h,v,receipt⟩ := s.raw_search g flags
  obtain ⟨y,a,run,ok,eq,norm⟩ := s.align v
  exact ⟨y,_,q,r,.go h run,ok,receipt.align eq norm⟩

end FastLDMI.Numeric.Dispatch.Engine
