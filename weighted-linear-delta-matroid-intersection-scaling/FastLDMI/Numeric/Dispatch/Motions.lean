import FastLDMI.Numeric.Dispatch.Trials

/-!
# Progress and price bills of executed movements

A common trial costs its actual terminal count times the accepted width
in the observation budget. The proof tracks a possible change of physical
realization during preparation. Individual trials force a geometric drop
after the unmarked maximum has been found.
-/

open Finset LDMI LDMI.Check

namespace FastLDMI.Numeric.Dispatch.Engine

open Scaling Machine

variable {I K X : Type} [Fintype I] [DecidableEq I] [Field K] {t m : ℕ}
    {E : Engine t m I K X} {x y : Node t m X} {A : Mat (Axes (Fin t) I) K}
    {b : I → ℤ} {z : Zone} {P : Mask m}

structure Motion (E : Engine t m I K X) (b : I → ℤ) (z : Zone)
    (x y : Node t m X) (j : Bill) (δ : ℕ) : Prop where
  events : Snapshot.Interval b (E.snap x) (E.snap y) j
  live : E.live y = E.live x
  kept : y.tree.verts ⊆ x.tree.verts
  flags : E.flagged z y
  pos : 0 < δ
  paid : j.rent = (E.live x).card * δ
  upper : ∀ L, z.cap = some L → δ ≤ L
  progress : z.cap = some δ ∨ y.tree.verts.card < x.tree.verts.card ∨
    ¬(E.face y).chart.stopped

theorem System.common (s : E.System A b) (g : E.Good x A b) (flags : E.flagged z x)
    (q : Query E.data x.tree (E.face x) P false z.cap)
    (unit : z.high = true → z.cap = some 1) :
    ∃ y a j δ, E.Common z P x y a ∧ E.Normal y A b ∧ E.Motion b z x y j δ := by
  obtain ⟨u,a,d,j,test,tr⟩ := s.trial g q unit
  have gu : E.Good ⟨x.tree,u⟩ A b := ⟨tr.stored,tr.valid⟩
  obtain ⟨v,k,up,ok,eq,val⟩ := s.up gu tr.query tr.width
  change E.views.face v = (E.views.face u).raise (x.tree.prices d) at eq
  have gv : E.Good ⟨x.tree.shorten d,v⟩ A b := ⟨ok,val⟩
  obtain ⟨y,c,run,normal,out,norm⟩ := s.align gv
  change E.face y = E.views.face v at out
  have l : E.face y = (E.views.face u).raise (x.tree.prices d) := out.trans eq
  have ly : E.live y = E.live x := by
    rw [live,l]
    exact tr.live
  obtain ⟨r,size,_,sel,e⟩ := tr.query.chosen
  have common : r ≠ .individual := by intro h; simp [h] at e
  obtain ⟨w,hw⟩ := sel.nonempty tr.query.ready
  have p := common_bill (x:=E.views.face u) b tr.valid.shape sel tr.width
    List.mem_finRange common hw
  have whole := tr.events.trans p
  have snap : E.snap y = ((E.views.face u).raise (x.tree.prices d)).snap (x.tree.shorten d) := by
    rw [snap,out]
    have e' : (E.views.face v).snap y.tree = (E.views.face v).snap (x.tree.shorten d) :=
      Face.snap_eq norm.kept.equiv
    rw [e',eq]
  rw [← snap] at whole
  refine ⟨y,_,_,_,.go test up run,normal,whole,ly,norm.kept.subset,?_,
    tr.width.pos _ hw,?_,fun L h => tr.width.bound_cap hw h,?_⟩
  · intro high
    rw [l,tr.same high]
    exact flags high
  · simp only [Bill.add,Bill.move,Bill.zero,tr.fixed,tr.live,Nat.zero_add,Nat.add_zero]
  · rcases tr.width.advance hw with bound|zero|tight
    · exact Or.inl bound
    · have drop : y.tree.verts.card + (x.tree.shorten d).zeroEdges.card ≤ x.tree.verts.card :=
        norm.drop
      have := card_pos.mpr zero
      exact Or.inr (Or.inl (by omega))
    · rw [l]
      exact Or.inr (Or.inr tight)

structure Special (E : Engine t m I K X) (b : I → ℤ) (x y : Node t m X) : Prop where
  live : E.live y ⊆ E.live x
  drop : 16*y.tree.verts.card ≤ 15*x.tree.verts.card
  marks : (E.face y).marks = (E.face x).marks
  same : (E.snap y).potential b = (E.snap x).potential b

theorem System.individual (s : E.System A b) (g : E.Good x A b)
    (q : Query E.data x.tree (E.face x) P true none) :
    ∃ y a, E.Individual P x y a ∧ E.Normal y A b ∧ E.Special b x y := by
  obtain ⟨r,size,_,sel,e⟩ := q.chosen
  have : r = .individual := of_decide_eq_true e.symm
  subst r
  obtain ⟨u,k,test,ok,eq,wd⟩ := s.ask g q
  let d := E.views.answer u
  have gu : E.Good ⟨x.tree,u⟩ A b := by
    refine ⟨ok,?_⟩
    change Valid A b _ (E.views.face u)
    rw [eq]
    exact g.valid
  have qu : Query E.data x.tree (E.views.face u) P true none := by rw [eq]; exact q
  have wu : x.tree.Width (E.views.face u).chart P true
      (x.tree.limit none (List.finRange m)) d := by rw [eq]; exact wd
  obtain ⟨v,h,up,k',eq',val⟩ := s.up gu qu wu
  change E.views.face v = (E.views.face u).raise (x.tree.prices d) at eq'
  obtain ⟨w,p,mx,kw,out⟩ := s.logic.maximum k' val
  obtain ⟨M,t',f,step,maximum,ff⟩ := out
  have vw : Valid A b (x.tree.shorten d) (E.views.face w) := by
    rw [ff]
    exact val.pivot step
  have gw : E.Good ⟨x.tree.shorten d,w⟩ A b := ⟨kw,vw⟩
  obtain ⟨y,j,run,normal,yy,norm⟩ := s.align gw
  change E.face y = E.views.face w at yy
  have xym : ((E.face x).raise (x.tree.prices d)).Maximum (E.face y) := by
    rw [yy,← eq,← eq']
    exact ⟨_,_,_,step,maximum,ff⟩
  have yt : y.tree = (x.tree.shorten d).normalize (E.face y).chart.live (List.finRange m) := by
    rw [yy]
    cases run
    rfl
  obtain ⟨_,_,live,drop,marks,same⟩ :=
    individual_boundary g.valid sel wd List.mem_finRange xym yt
  exact ⟨_,_,.go test up mx run,normal,live,drop,marks,same⟩

end FastLDMI.Numeric.Dispatch.Engine
