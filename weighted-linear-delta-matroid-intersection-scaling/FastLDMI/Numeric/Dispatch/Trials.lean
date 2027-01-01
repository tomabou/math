import FastLDMI.Numeric.Dispatch.MoveExec

/-!
# Correctness of the dispatcher for width trials

The query after a preparation is made in the new physical chart. Its
support and fees may have changed. The live set and the absence of a
tight pair are proved to be unchanged in the required directions.
-/

open Finset LDMI LDMI.Check

namespace FastLDMI.Numeric.Dispatch.Engine

open Scaling Machine

variable {I K X : Type} [Fintype I] [DecidableEq I] [Field K] {t m : ℕ}
    {E : Engine t m I K X} {x : Node t m X} {A : Mat (Axes (Fin t) I) K}
    {b : I → ℤ} {z : Zone} {P : Mask m} {ind : Bool} {c : Option ℕ} {d : Fin m → ℕ}

theorem System.ask (s : E.System A b) (g : E.Good x A b)
    (q : Query E.data x.tree (E.face x) P ind c) :
    ∃ u a, E.Ask P ind c x ⟨x.tree,u⟩ (E.views.answer u) a ∧
      E.views.ok x.tree u ∧ E.views.face u = E.face x ∧
      x.tree.Width (E.face x).chart P ind (x.tree.limit c (List.finRange m))
        (E.views.answer u) := by
  obtain ⟨u,a,run,ok,eq,w⟩ := s.logic.width g.stored g.valid q List.mem_finRange
  exact ⟨u,_,.go run,ok,eq,w⟩

theorem System.up (s : E.System A b) (g : E.Good x A b)
    (q : Query E.data x.tree (E.face x) P ind c)
    (wd : x.tree.Width (E.face x).chart P ind (x.tree.limit c (List.finRange m)) d) :
    ∃ u a, E.Up P ind d x ⟨x.tree.shorten d,u⟩ a ∧
      E.views.ok (x.tree.shorten d) u ∧
      E.views.face u = (E.face x).raise (x.tree.prices d) ∧
      Valid A b (x.tree.shorten d) (E.views.face u) := by
  obtain ⟨u,a,run,ok,eq⟩ := s.logic.raise g.stored g.valid q List.mem_finRange wd
  refine ⟨u,_,.go run,ok,eq,?_⟩
  obtain ⟨_,_,_,sel,_⟩ := q.chosen
  rw [eq]
  exact g.valid.raise List.mem_finRange sel.independent wd

structure Tried (E : Engine t m I K X) (A : Mat (Axes (Fin t) I) K) (b : I → ℤ)
    (z : Zone) (P : Mask m) (x : Node t m X) (u : X) (d : Fin m → ℕ) (j : Bill) : Prop where
  stored : E.views.ok x.tree u
  valid : Valid A b x.tree (E.views.face u)
  query : Query E.data x.tree (E.views.face u) P false z.cap
  width : x.tree.Width (E.views.face u).chart P false
    (x.tree.limit z.cap (List.finRange m)) d
  events : Snapshot.Interval b (E.snap x) ((E.views.face u).snap x.tree) j
  fixed : j.rent = 0
  live : (E.views.face u).chart.live = E.live x
  same : z.high = true → E.views.face u = E.face x

theorem System.trial (s : E.System A b) (g : E.Good x A b)
    (q : Query E.data x.tree (E.face x) P false z.cap)
    (unit : z.high = true → z.cap = some 1) :
    ∃ u a d j, E.Trial z P x ⟨x.tree,u⟩ d a ∧ E.Tried A b z P x u d j := by
  by_cases top : z.high = true
  · obtain ⟨r,size,_,sel,_⟩ := q.chosen
    refine ⟨_,_,_,_,.unit x top,g.stored,g.valid,q,?_,.empty _,rfl,rfl,fun _ => rfl⟩
    rw [unit top]
    exact Tree.Width.unit g.valid.signs g.valid.aligned g.valid.lower.nonneg q.stopped
      q.ready.pos (sel.nonempty q.ready) _
  have low : z.high = false := Bool.eq_false_iff.mpr top
  cases cap : z.cap with
  | none =>
    have q' := q
    rw [cap] at q'
    obtain ⟨u,a,h,k,e,wd⟩ := s.ask g q'
    refine ⟨_,_,_,Bill.zero,.small low cap h,k,?_,?_,?_,?_,rfl,?_,fun _ => e⟩
    · rw [e]; exact g.valid
    · rw [e]; exact q
    · rw [e,cap]; exact wd
    · rw [e]; exact .empty _
    · rw [e]; rfl
  | some L =>
    have pos := q.proper L cap
    obtain ⟨v,p,h,k,op⟩ := s.logic.prepare g.stored g.valid q.stopped L pos
    obtain ⟨valid,live,stop⟩ := g.valid.open_cache op
    obtain ⟨j,part,fixed,_⟩ := g.valid.open_bill op
    have qr : Query E.data x.tree (E.views.face v) P false z.cap := by
      refine ⟨?_,stop q.stopped,q.proper,q.long,?_⟩
      · rw [live]; exact q.ready
      · rw [live]; exact q.chosen
    have g' : E.Good ⟨x.tree,v⟩ A b := ⟨k,valid⟩
    have qr' := qr
    rw [cap] at qr'
    obtain ⟨u,a,test,k',e,wd⟩ := s.ask g' qr'
    change E.views.face u = E.views.face v at e
    refine ⟨_,_,_,j,.medium low cap h test,k',?_,?_,?_,?_,fixed,?_,fun h => False.elim (top h)⟩
    · rw [e]; exact valid
    · rw [e]; exact qr
    · rw [e,cap]; exact wd
    · rw [e]; exact part
    · rw [e]; exact live

end FastLDMI.Numeric.Dispatch.Engine
