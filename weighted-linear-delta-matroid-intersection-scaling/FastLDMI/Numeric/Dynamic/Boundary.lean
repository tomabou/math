import FastLDMI.Numeric.Dynamic.Stage

/-!
# Boundary requests

The clear cache state is recovered on release. The individual movement
and its unmarked maximum search are each performed outside the period.
No mark credit is transferred across a reset.
-/

open Finset LDMI LDMI.Check

namespace FastLDMI.Numeric.Dynamic.Rules

open Scaling Machine Dispatch Dispatch.Engine

variable {t m fee u : ℕ} {I K X : Type} [Fintype I] [DecidableEq I] [Field K]
    {E : Engine t m I K X} {A : Mat (Axes (Fin t) I) K} {b : I → ℤ}
    {C : Cache t m X} {z : Zone} {x y : Node t m X} {a : Clock} {P : Mask m}
    (rules : Rules E A b C u fee)

include rules


theorem fresh_align (g : E.Good x A b) (fresh : C.clear x)
    (room : C.height x ≤ E.peak)
    (h : E.Align x y a) : C.clear y ∧ C.height y ≤ C.height x ∧ a.physical ≤ fee*E.n := by
  cases h with
  | go run =>
    simpa only [alignClock,Clock.add_physical,Clock.fields,Clock.value,Clock.call,Nat.zero_add]
      using rules.normalize g fresh room run

theorem individual_ask {d : Fin m → ℕ} (g : E.Good x A b) (fresh : C.clear x)
    (room : C.height x ≤ E.peak)
    (q : Query E.data x.tree (E.face x) P true none) (picked : C.picked x P)
    (h : E.Ask P true none x y d a) :
    C.picked y P ∧ C.clear y ∧ C.height y ≤ C.height x ∧ a.physical ≤ fee*E.n := by
  cases h with
  | go run =>
    simpa only [askClock,Clock.add_physical,Clock.fields,Clock.value,Clock.call,Nat.zero_add]
      using rules.individual g fresh room q picked run

theorem individual_raise {d : Fin m → ℕ} (g : E.Good x A b) (fresh : C.clear x)
    (room : C.height x ≤ E.peak)
    (q : Query E.data x.tree (E.face x) P true none) (picked : C.picked x P)
    (wd : x.tree.Width (E.face x).chart P true (x.tree.limit none (List.finRange m)) d)
    (h : E.Up P true d x y a) :
    C.clear y ∧ C.height y ≤ C.height x ∧ a.physical ≤ fee*E.n := by
  cases h with
  | go run =>
    simpa only [upClock,Clock.add_physical,Clock.fields,Clock.value,Clock.call,Nat.zero_add]
      using rules.advance g fresh room q picked wd run

theorem individual_cost (s : E.System A b) (g : E.Good x A b) (fresh : C.clear x)
    (room : C.height x ≤ E.peak)
    (q : Query E.data x.tree (E.face x) P true none) (picked : C.picked x P) (h : E.Individual P x y a) :
    C.clear y ∧ C.height y ≤ C.height x ∧ a.physical ≤ 4*fee*E.n := by
  cases h with
  | go test inc mx norm =>
    obtain ⟨v,k,run,ok,eq,wd⟩ := s.ask g q
    obtain ⟨rfl,rfl,rfl⟩ := test.unique s.logic.deterministic run
    obtain ⟨still,f,h₀,k₀⟩ := rules.individual_ask g fresh room q picked run
    have gv : E.Good ⟨x.tree,v⟩ A b := by
      refine ⟨ok,?_⟩
      change Valid A b _ (E.views.face v)
      rw [eq]
      exact g.valid
    have qv : Query E.data x.tree (E.views.face v) P true none := by rw [eq]; exact q
    have wv : x.tree.Width (E.views.face v).chart P true
        (x.tree.limit none (List.finRange m)) (E.views.answer v) := by rw [eq]; exact wd
    obtain ⟨w,j,up,k',_,val⟩ := s.up gv qv wv
    obtain ⟨rfl,rfl⟩ := inc.unique s.logic.deterministic up
    obtain ⟨f',h₁,k₁⟩ := rules.individual_raise gv f (h₀.trans room) qv still wv up
    have gw : E.Good ⟨x.tree.shorten (E.views.answer v),w⟩ A b := ⟨k',val⟩
    obtain ⟨r,p,work,k'',_,_,_,step,_,eq'⟩ := s.logic.maximum k' val
    obtain ⟨rfl,rfl⟩ := s.logic.deterministic work mx
    obtain ⟨f'',h₂,k₂⟩ := rules.maximum gw f' (h₁.trans (h₀.trans room)) work
    have gr : E.Good ⟨x.tree.shorten (E.views.answer v),r⟩ A b := by
      refine ⟨k'',?_⟩
      change Valid A b _ (E.views.face r)
      rw [eq']
      exact val.pivot step
    obtain ⟨out,h₃,k₃⟩ := rules.fresh_align gr f'' (h₂.trans (h₁.trans (h₀.trans room))) norm
    refine ⟨out,h₃.trans (h₂.trans (h₁.trans h₀)),?_⟩
    simp only [Clock.add_physical,Clock.call,Nat.mul_assoc 4]
    omega

theorem enter_cost (s : E.System A b) (n : E.Normal x A b) (fresh : C.clear x)
    (room : C.height x ≤ E.peak)
    (pos : 0 < (E.live x).card) (h : E.Opening x y a) :
    C.active (E.window x).zone y ∧ C.height y ≤ C.height x ∧
      a.physical + C.reserve (E.window x).zone y ≤
      2*fee*E.n := by
  cases h with
  | plain _ reset =>
    obtain ⟨on,h₀,cost⟩ := rules.reset n fresh room pos reset
    refine ⟨on,h₀,?_⟩
    simp only [header,Clock.add_physical,Clock.value,Clock.fields,Clock.call,Nat.zero_add,
      Nat.mul_assoc 2]
    omega
  | marked high reset watch =>
    obtain ⟨v,p,h,k,e⟩ := s.logic.reset n.stored n.valid
    obtain ⟨rfl,rfl⟩ := E.functional _ s.logic.deterministic h reset
    obtain ⟨on,h₀,cost⟩ := rules.reset n fresh room pos h
    have ok : E.Normal ⟨x.tree,v⟩ A b := by
      refine ⟨⟨k,?_⟩,n.positive,?_⟩
      · change Valid A b _ (E.views.face v)
        rw [e]; exact n.valid.reset
      · change x.tree.Reduced (E.views.face v).chart.live
        rw [e]; exact n.reduced
    have flags : ∀ i, ((E.views.face v).marks i).seen = none := by rw [e]; intro i; rfl
    obtain ⟨on',h₁,cost'⟩ := rules.watch ok on (h₀.trans room) high flags watch
    refine ⟨on',h₁.trans h₀,?_⟩
    simp only [header,Clock.add_physical,Clock.value,Clock.fields,Clock.call,Nat.zero_add,
      Nat.mul_assoc 2]
    dsimp only at cost'
    omega

theorem finish_cost {r : Route m} (s : E.System A b) (n : E.Normal x A b)
    (active : C.active z x) (room : C.height x ≤ E.peak)
    (q : ∀ P, r = Route.special P → Query E.data x.tree (E.face x) P true none ∧ C.picked x P)
    (h : E.Finish r x y a) :
    C.clear y ∧ C.height y ≤ C.height x ∧ a.physical ≤ C.reserve z x + 5*fee*E.n := by
  cases h with
  | cut release =>
    obtain ⟨out,_,h₀,cost⟩ := rules.release n active room release
    refine ⟨out,h₀,?_⟩
    simp only [closing,Clock.add_physical,Clock.call,Clock.fields,Nat.add_zero,Nat.mul_assoc 5]
    omega
  | @special _ _ _ P _ _ release individual =>
    obtain ⟨v,p,work,k,out⟩ := s.release n
    obtain ⟨rfl,rfl⟩ := E.functional _ s.logic.deterministic work release
    obtain ⟨clear,carry,h₀,cost⟩ := rules.release n active room work
    obtain ⟨old,chosen⟩ := q P rfl
    have eq : (E.views.face v).chart.live = (E.face x).chart.live := out.live
    have query : Query E.data x.tree (E.views.face v) P true none := by
      refine ⟨?_,out.stopped old.stopped,old.proper,old.long,?_⟩
      · rw [eq]; exact old.ready
      · rw [eq]; exact old.chosen
    obtain ⟨done,h₁,cost'⟩ := rules.individual_cost s k.toGood clear (h₀.trans room) query (carry _ chosen) individual
    refine ⟨done,h₁.trans h₀,?_⟩
    rw [Nat.mul_assoc 4] at cost'
    simp only [closing,Clock.add_physical,Clock.call,Clock.fields,Nat.add_zero,Nat.mul_assoc 5]
    omega

end FastLDMI.Numeric.Dynamic.Rules
