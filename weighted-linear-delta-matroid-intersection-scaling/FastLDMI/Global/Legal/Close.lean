import FastLDMI.Global.Legal.Open

/-! # The selected components survive release up to the individual call -/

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

theorem Access.releasing (n : E.Normal x A b)
    (on : C.active z x) (cap : C.height x ≤ E.peak) :
    ∃ v p, E.call x .release v p ∧ E.Normal ⟨x.tree,v⟩ A b ∧
      E.Released b x ⟨x.tree,v⟩ ∧ C.clear ⟨x.tree,v⟩ ∧
      (∀ P, C.picked x P → C.picked ⟨x.tree,v⟩ P) ∧ C.height ⟨x.tree,v⟩ ≤ C.height x ∧
      p ≤ C.reserve z x + fee*E.n := by
  obtain ⟨v,p,run,k,op,out,keep,ht,cost⟩ := ops.release n on cap
  obtain ⟨val,live,stop⟩ := n.valid.open_cache op
  have reduced : x.tree.Reduced (E.views.face v).chart.live := by
    rw [live]; exact n.reduced
  obtain ⟨q,iv,rent,zero⟩ := n.valid.open_bill op
  refine ⟨v,p,run,⟨⟨k,val⟩,n.positive,reduced⟩,⟨⟨?_,?_⟩,live,stop⟩,out,keep,ht,cost⟩
  · change ((E.views.face v).snap x.tree).z = _
    rcases op with h|⟨M,d,u,_,e,h⟩
    · rw [h]; rfl
    · rw [h,e rfl,Face.watch_empty]; rfl
  · rcases op with h|⟨M,d,u,step,e,h⟩
    · change ((E.views.face v).snap x.tree).potential b = _
      rw [h]; rfl
    · change ((E.views.face v).snap x.tree).potential b = _
      rw [h,e rfl,Face.watch_empty]
      simpa [Bill.zero] using (n.valid.pivot_bill step).potential_eq

theorem Access.finish (book : E.Book A b w x v r c es)
    (on : C.active w.zone v) (cap : C.height v ≤ E.peak)
    (pick : ∀ P, r = Route.special P → C.picked v P) :
    ∃ y d, E.Finish r v y d ∧ E.Normal y A b ∧ E.Exit b r v y ∧
      C.clear y ∧ C.height y ≤ C.height v ∧ d.physical ≤ C.reserve w.zone v + 5*fee*E.n := by
  obtain ⟨z,p,run,n,k,f,keep,h₀,k₀⟩ := ops.releasing book.endstate on cap
  rcases book.finished with ⟨rfl,_⟩|⟨P,rfl,query⟩
  · refine ⟨_,_,.cut run,n,⟨k.same,k.live.le,le_rfl,fun _ => k.live,by simp⟩,f,h₀,?_⟩
    simp only [closing,Clock.add_physical,Clock.call,Clock.fields,Nat.add_zero,Nat.mul_assoc 5]
    omega
  · let q : Node t m X := ⟨v.tree,z⟩
    have l : (E.face q).chart.live = (E.face v).chart.live := k.live
    have query' : Query E.data q.tree (E.face q) P true none := by
      refine ⟨?_,k.stopped query.stopped,query.proper,query.long,?_⟩
      · rw [l]; exact query.ready
      · rw [l]; exact query.chosen
    obtain ⟨y,j,h,ok,f,out,h₁,k₁⟩ := ops.special n.toGood f (h₀.trans cap) (keep _ (pick P rfl)) query'
    have neutral : E.Neutral b q y := by
      refine ⟨?_,f.same⟩
      funext i
      change ((E.face y).marks i).z = ((E.face q).marks i).z
      rw [f.marks]
    have drop : 16*y.tree.verts.card ≤ 15*v.tree.verts.card := f.drop
    refine ⟨y,_,.special run h,ok,⟨k.same.trans neutral,f.live.trans k.live.le,
      by omega,by simp,fun _ _ => drop⟩,out,h₁.trans h₀,?_⟩
    rw [Nat.mul_assoc 4] at k₁
    simp only [closing,Clock.add_physical,Clock.call,Clock.fields,Nat.add_zero,Nat.mul_assoc 5]
    omega
end
end FastLDMI.Numeric.Dispatch.Engine
