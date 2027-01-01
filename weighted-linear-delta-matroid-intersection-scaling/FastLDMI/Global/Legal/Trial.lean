import FastLDMI.Global.Legal.Search

/-! # Paid width trials follow any preparation in the same updated store -/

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

theorem Access.call_ask (g : E.Good x A b) (ready : C.ready z x)
    (room : C.height x ≤ E.peak) (low : z.high = false)
    (q : Query E.data x.tree (E.face x) P false z.cap) :
    ∃ v a, E.Ask P false z.cap x ⟨x.tree,v⟩ (E.views.answer v) a ∧
      E.views.ok x.tree v ∧ E.views.face v = E.face x ∧
      x.tree.Width (E.face x).chart P false (x.tree.limit z.cap (List.finRange m))
        (E.views.answer v) ∧ C.ready z ⟨x.tree,v⟩ ∧ C.height ⟨x.tree,v⟩ ≤ C.height x ∧
      ∀ i ∈ P, a.physical + C.reserve z ⟨x.tree,v⟩ ≤ C.reserve z x +
        fee*breadth E.data.M u z (E.views.answer v i) := by
  obtain ⟨v,p,h,k,e,wd,on,ht,cost⟩ := ops.ask g ready room low q
  exact ⟨v,_,.go h,k,e,wd,on,ht,by
    simpa only [askClock,Clock.add_physical,Clock.fields,Clock.value,Clock.call,Nat.zero_add]
      using cost⟩

theorem Access.trial (n : E.Normal x A b) (active : C.active z x) (room : C.height x ≤ E.peak)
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
    have ready : C.ready z x := ⟨active,by simp [Zone.marked,cap]⟩
    obtain ⟨v,a,h,k,e,wd,on,ht,cost⟩ := ops.call_ask g ready room low q
    rw [cap] at h wd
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
    obtain ⟨v,p,h,k,op,ready,ht,cost⟩ := ops.prepare n active room low cap pos q.stopped
    obtain ⟨valid,live,stop⟩ := g.valid.open_cache op
    obtain ⟨j,part,fixed,_⟩ := g.valid.open_bill op
    have qr : Query E.data x.tree (E.views.face v) P false z.cap := by
      refine ⟨?_,stop q.stopped,q.proper,q.long,?_⟩
      · rw [live]; exact q.ready
      · rw [live]; exact q.chosen
    have g' : E.Good ⟨x.tree,v⟩ A b := ⟨k,valid⟩
    obtain ⟨v',a,test,k',e,wd,on,ht',bound⟩ := ops.call_ask g' ready (ht.trans room) low qr
    rw [cap] at test wd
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
end
end FastLDMI.Numeric.Dispatch.Engine
