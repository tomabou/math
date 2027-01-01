import FastLDMI.Global.Legal.Align

/-! # Guarded searches in the two observation regimes -/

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

include s ops

theorem Access.raw_search (n : E.Normal x A b) (active : C.active z x) (cap : C.height x ≤ E.peak)
    (flags : E.flagged z x) (room : z.high = true → 128*E.data.M < (E.live x).card) :
    ∃ v p q r, E.call x (searchRequest z) v p ∧
      E.Good ⟨x.tree,v⟩ A b ∧ E.Receipt b z x ⟨x.tree,v⟩ q r ∧
      C.active z ⟨x.tree,v⟩ ∧ C.height ⟨x.tree,v⟩ ≤ C.height x ∧
        p + C.reserve z ⟨x.tree,v⟩ ≤ C.reserve z x +
        fee*stageWeight E.data.M u z ⟨q,r,0⟩ := by
  cases hi : z.high with
  | true =>
    have seen := flags hi
    obtain ⟨v,p,h,k,on,ht,r,tr,cost⟩ := ops.batch n active cap hi (room hi) seen
    obtain ⟨ok,f⟩ := n.valid.marked seen tr
    obtain ⟨q,zq,fix,flip⟩ := n.valid.batch_bill seen tr
    have batch := tr.batch s.four
    obtain ⟨_,d,_,_,flips⟩ := batch.total s.layout n.valid.lower.nonneg
    have bound := card_le_univ d
    refine ⟨v,p,q,r,?_,⟨k,ok⟩,⟨zq,fix,by omega,Subset.rfl,fun _ => f,
      fun _ => batch.ended,by simp [hi],fun _ => tr,fun _ => flip⟩,on,ht,?_⟩
    · simp only [searchRequest,hi,if_true]
      exact h
    · simpa only [stageWeight,hi,if_true] using cost
  | false =>
    obtain ⟨y,p,work,k,op,on,ht,cost⟩ := ops.consume n active cap hi
    have g := n.toGood
    have low := Bool.eq_false_iff.mp hi
    obtain ⟨q,zq,fix,bound,_⟩ := g.valid.consume_bill op
    have r : E.Good ⟨x.tree,y⟩ A b ∧ E.Receipt b z x ⟨x.tree,y⟩ q (stop 0) := by
      refine ⟨⟨k,?_⟩,zq,fix,bound,Subset.rfl,fun h => False.elim (low h),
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
    obtain ⟨ok,receipt⟩ := r
    have h : E.call x (searchRequest z) y p := by
      simpa only [searchRequest,hi,Bool.false_eq_true,if_false] using work
    have le : changed (E.face x).marks (E.views.face y).marks ≤ q.up + q.down :=
      changed_bound receipt.events
    refine ⟨y,p,q,stop 0,h,ok,receipt,on,ht,cost.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ ?_) _)⟩
    rw [below_eq hi]
    have := seek_le hi E.data.M u 0
    dsimp only
    omega

theorem Access.search (n : E.Normal x A b) (active : C.active z x) (cap : C.height x ≤ E.peak)
    (flags : E.flagged z x) (room : z.high = true → 128*E.data.M < (E.live x).card) :
    ∃ y a q r, E.Search z x y a ∧ E.Normal y A b ∧ E.Receipt b z x y q r ∧
      C.active z y ∧ C.height y ≤ C.height x ∧ a.physical + C.reserve z y ≤ C.reserve z x +
        2*fee*stageWeight E.data.M u z ⟨q,r,0⟩ := by
  obtain ⟨v,p,q,r,h,k,receipt,on,ht,cost⟩ := ops.raw_search s n active cap flags room
  obtain ⟨y,a,run,ok,eq,norm,on',ht',cost'⟩ := ops.active_align k on (by omega)
  refine ⟨y,_,q,r,.go h run,ok,receipt.align eq norm,on',ht'.trans ht,?_⟩
  have := Nat.mul_le_mul_left fee (stageWeight_least E.data.M u z ⟨q,r,0⟩)
  rw [Clock.add_physical,Nat.mul_assoc 2]
  simp only [searchClock,Clock.add_physical,Clock.fields,Clock.call,Nat.zero_add]
  omega
end
end FastLDMI.Numeric.Dispatch.Engine
