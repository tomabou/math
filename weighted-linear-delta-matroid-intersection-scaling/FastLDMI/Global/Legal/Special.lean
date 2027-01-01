import FastLDMI.Global.Legal.Stage

/-! # An individual action consumes its selected size certificate -/

open Finset LDMI LDMI.Check
namespace FastLDMI.Numeric.Dispatch.Engine

open Scaling Machine Numeric.Dynamic
noncomputable section

variable {t m fee u : ℕ} {I K X : Type} [Fintype I] [DecidableEq I] [Field K]
    {E : Engine t m I K X} {A : Mat (Axes (Fin t) I) K} {b : I → ℤ}
    {C : Dynamic.Cache t m X} {z : Zone} {w : Window}
    {x x₀ base y v : Node t m X} {a c : Clock} {P : Mask m}
    {e : Event} {es : List Event} {p : Panel} {ps : List Panel}
    {q j : Bill} {r : Route m} {δ f α : ℕ}

variable (s : E.Dimensions) (ops : E.Access A b C u fee)

include ops

theorem Access.special (g : E.Good x A b)
    (fresh : C.clear x) (room : C.height x ≤ E.peak) (picked : C.picked x P)
    (q : Query E.data x.tree (E.face x) P true none) :
    ∃ y a, E.Individual P x y a ∧ E.Normal y A b ∧ E.Special b x y ∧
      C.clear y ∧ C.height y ≤ C.height x ∧ a.physical ≤ 4*fee*E.n := by
  obtain ⟨r,size,_,sel,e⟩ := q.chosen
  have : r = .individual := of_decide_eq_true e.symm
  subst r
  obtain ⟨u,k,test,ok,eq,wd,picked',f₀,h₀,k₀⟩ := ops.individual g fresh room q picked
  let d := E.views.answer u
  have gu : E.Good ⟨x.tree,u⟩ A b := by
    refine ⟨ok,?_⟩
    change Valid A b _ (E.views.face u)
    rw [eq]
    exact g.valid
  have qu : Query E.data x.tree (E.views.face u) P true none := by rw [eq]; exact q
  have wu : x.tree.Width (E.views.face u).chart P true
      (x.tree.limit none (List.finRange m)) d := by rw [eq]; exact wd
  obtain ⟨v,h,up,k',eq',f₁,h₁,k₁⟩ := ops.advance gu f₀ (h₀.trans room) qu picked' wu
  change E.views.face v = (E.views.face u).raise (x.tree.prices d) at eq'
  have val : Valid A b (x.tree.shorten d) (E.views.face v) := by
    rw [eq',eq]
    exact g.valid.raise List.mem_finRange sel.independent wd
  have gv : E.Good ⟨x.tree.shorten d,v⟩ A b := ⟨k',val⟩
  obtain ⟨w,p,mx,kw,out,f₂,h₂,k₂⟩ := ops.maximum gv f₁ (h₁.trans (h₀.trans room))
  obtain ⟨M,t',f,step,maximum,ff⟩ := out
  have vw : Valid A b (x.tree.shorten d) (E.views.face w) := by
    rw [ff]
    exact val.pivot step
  have gw : E.Good ⟨x.tree.shorten d,w⟩ A b := ⟨kw,vw⟩
  obtain ⟨y,j,run,normal,yy,norm,f₃,h₃,k₃⟩ :=
    ops.clear_align gw f₂ (h₂.trans (h₁.trans (h₀.trans room)))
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
  refine ⟨_,_,.go (.go test) (.go up) mx run,normal,⟨live,drop,marks,same⟩,
    f₃,h₃.trans (h₂.trans (h₁.trans h₀)),?_⟩
  simp only [askClock,upClock,Clock.add_physical,Clock.value,Clock.fields,
    Clock.call,Nat.zero_add,Nat.mul_assoc 4]
  omega
end
end FastLDMI.Numeric.Dispatch.Engine
