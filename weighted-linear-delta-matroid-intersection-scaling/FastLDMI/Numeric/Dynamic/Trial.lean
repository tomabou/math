import FastLDMI.Numeric.Dynamic.Search

/-!
# The upper unit move and lower width trials

A capped trial pays for the preparation and the test. Only changes of
marks during the preparation enter the observation account. In the
uncapped case the bound uses the accepted increment on a selected vertex.
-/

open Finset LDMI LDMI.Check

namespace FastLDMI.Numeric.Dynamic.Rules

open Scaling Machine Dispatch Dispatch.Engine

variable {t m fee u : ℕ} {I K X : Type} [Fintype I] [DecidableEq I] [Field K]
    {E : Engine t m I K X} {A : Mat (Axes (Fin t) I) K} {b : I → ℤ}
    {C : Cache t m X} {z : Zone} {x y : Node t m X} {a : Clock} {P : Mask m}
    (rules : Rules E A b C u fee)

include rules


theorem ask_cost {d : Fin m → ℕ} (g : E.Good x A b) (ready : C.ready z x) (room : C.height x ≤ E.peak)
    (low : z.high = false) (q : Query E.data x.tree (E.face x) P false z.cap)
    (h : E.Ask P false z.cap x y d a) :
    C.ready z y ∧ C.height y ≤ C.height x ∧ ∀ i ∈ P,
      a.physical + C.reserve z y ≤ C.reserve z x + fee*breadth E.data.M u z (d i) := by
  cases h with
  | go run =>
    simpa only [askClock,Clock.add_physical,Clock.fields,Clock.value,Clock.call,Nat.zero_add]
      using rules.ask g ready room low q run

theorem raise_cost {d : Fin m → ℕ} (g : E.Good x A b) (ready : C.ready z x) (room : C.height x ≤ E.peak)
    (q : Query E.data x.tree (E.face x) P false z.cap)
    (wd : x.tree.Width (E.face x).chart P false (x.tree.limit z.cap (List.finRange m)) d)
    (h : E.Up P false d x y a) :
    C.active z y ∧ C.height y ≤ C.height x + rise E.data.M z ∧ ∀ i ∈ P,
      a.physical + C.reserve z y ≤ C.reserve z x + fee*breadth E.data.M u z (d i) := by
  cases h with
  | go run =>
    simpa only [upClock,Clock.add_physical,Clock.fields,Clock.value,Clock.call,Nat.zero_add]
      using rules.raise g ready room q wd run

theorem trial (s : E.System A b) (n : E.Normal x A b) (active : C.active z x) (room : C.height x ≤ E.peak)
    (q : Query E.data x.tree (E.face x) P false z.cap)
    (unit : z.high = true → z.cap = some 1) :
    ∃ v a d j, E.Trial z P x ⟨x.tree,v⟩ d a ∧ E.Tried A b z P x v d j ∧
      C.ready z ⟨x.tree,v⟩ ∧ C.height ⟨x.tree,v⟩ ≤ C.height x ∧ ∀ i ∈ P,
      a.physical + C.reserve z ⟨x.tree,v⟩ ≤ C.reserve z x +
        2*fee*(breadth E.data.M u z (d i) + (if z.high then 0 else j.up + j.down)) := by
  have g := n.toGood
  by_cases top : z.high = true
  · obtain ⟨r,size,_,sel,_⟩ := q.chosen
    refine ⟨_,_,_,_,.unit x top,⟨g.stored,g.valid,q,?_,.empty _,rfl,rfl,fun _ => rfl⟩,
      ⟨active,by simp [top]⟩,le_rfl,?_⟩
    · rw [unit top]
      exact Tree.Width.unit g.valid.signs g.valid.aligned g.valid.lower.nonneg q.stopped
        q.ready.pos (sel.nonempty q.ready) _
    · intro i _
      simp [Clock.fields,Clock.value]
  have low : z.high = false := Bool.eq_false_iff.mpr top
  cases cap : z.cap with
  | none =>
    have q' := q
    rw [cap] at q'
    obtain ⟨v,a,h,k,e,wd⟩ := s.ask g q'
    have ready : C.ready z x := ⟨active,by simp [Zone.marked,cap]⟩
    have h' := h
    rw [← cap] at h'
    obtain ⟨on,ht,cost⟩ := rules.ask_cost g ready room low q h'
    refine ⟨_,_,_,Bill.zero,.small low cap h,⟨k,?_,?_,?_,?_,rfl,?_,fun _ => e⟩,on,ht,?_⟩
    · rw [e]; exact g.valid
    · rw [e]; exact q
    · rw [e,cap]; exact wd
    · rw [e]; exact .empty _
    · rw [e]; rfl
    · intro i hi
      have := cost i hi
      simp only [Clock.add_physical,Clock.fields,Nat.zero_add,low,Bool.false_eq_true,if_false,Bill.zero,Nat.add_zero,
        Nat.mul_assoc 2]
      omega
  | some L =>
    have pos := q.proper L cap
    obtain ⟨v,p,h,k,op⟩ := s.logic.prepare g.stored g.valid q.stopped L pos
    obtain ⟨ready,ht,cost⟩ := rules.prepare n active room low cap pos q.stopped h
    obtain ⟨valid,live,stop⟩ := g.valid.open_cache op
    obtain ⟨j,part,fixed,_⟩ := g.valid.open_bill op
    have qr : Query E.data x.tree (E.views.face v) P false z.cap := by
      refine ⟨?_,stop q.stopped,q.proper,q.long,?_⟩
      · rw [live]; exact q.ready
      · rw [live]; exact q.chosen
    have g' : E.Good ⟨x.tree,v⟩ A b := ⟨k,valid⟩
    have qr' := qr
    rw [cap] at qr'
    obtain ⟨v',a,test,k',e,wd⟩ := s.ask g' qr'
    have test' := test
    rw [← cap] at test'
    obtain ⟨on,ht',bound⟩ := rules.ask_cost g' ready (ht.trans room) low qr test'
    change E.views.face v' = E.views.face v at e
    refine ⟨_,_,_,j,.medium low cap h test,⟨k',?_,?_,?_,?_,fixed,?_,fun h =>
      False.elim (top h)⟩,on,ht'.trans ht,?_⟩
    · rw [e]; exact valid
    · rw [e]; exact qr
    · rw [e,cap]; exact wd
    · rw [e]; exact part
    · rw [e]; exact live
    · intro i hi
      have k' := bound i hi
      have disp : changed (E.face x).marks (E.views.face v).marks ≤ j.up+j.down :=
        changed_bound part
      have le := Nat.mul_le_mul_left fee disp
      simp only [Clock.add_physical,Clock.fields,Clock.call,Nat.zero_add,low,Bool.false_eq_true,if_false,breadth_medium low cap,
        Nat.mul_assoc 2,Nat.mul_add] at k' cost le ⊢
      omega

end FastLDMI.Numeric.Dynamic.Rules
