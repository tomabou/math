import FastLDMI.Audit.Dual.Individual

/-!
# Release and the exceptional final movement

Release may switch representations. The price bound is preserved by the
actual open-cache operation, while its release law preserves mark values.
-/

open Finset LDMI LDMI.Check
namespace FastLDMI.Audit.Dual
open Scaling Numeric Numeric.Dispatch Numeric.Dispatch.Engine Signed

variable {I K X : Type} {t m : ℕ} {l : Limits}
    {E : Engine t m I K X} {x y u v : Node t m X} {a c : Clock}
    {P : Mask m} {d : Fin m → ℕ} {z : Zone} {w : Window} {r : Route m}

inductive FinishRun (l : Limits) (E : Engine t m I K X) :
    Route m → Node t m X → Node t m X → Clock → Prop where
  | cut {x v p} (release : E.call x .release v p) (fv : Frame l E ⟨x.tree,v⟩) :
      FinishRun l E .cut x ⟨x.tree,v⟩ (closing (t:=t) (m:=m) p)
  | special {x v p P y a} (release : E.call x .release v p) (fv : Frame l E ⟨x.tree,v⟩)
      (j : IndividualRun l E P ⟨x.tree,v⟩ y a) :
      FinishRun l E (.special P) x y (closing (t:=t) (m:=m) p + a)

theorem FinishRun.run (h : FinishRun l E r x y a) : E.Finish r x y a := by
  cases h with
  | cut release => exact .cut release
  | special release _ j => exact .special release j.run

theorem FinishRun.last (h : FinishRun l E r x y a) : Frame l E y := by
  cases h with
  | cut _ fv => exact fv
  | special _ _ j => exact j.last

variable [Fintype I] [DecidableEq I] [Field K]
    {A : Mat (Axes (Fin t) I) K} {b : I → ℤ}

variable {C : Dynamic.Cache t m X} {rate fee : ℕ}
    (ops : E.Access A b C rate fee)

include ops

theorem release {raw : X} {p : ℕ} (budget : DataBound l b)
    (fx : Frame l E x) (n : E.Normal x A b) (on : C.active z x)
    (cap : C.height x ≤ E.peak) (call : E.call x .release raw p) :
    E.Normal ⟨x.tree,raw⟩ A b ∧ E.Released b x ⟨x.tree,raw⟩ ∧
      Frame l E ⟨x.tree,raw⟩ ∧ C.clear ⟨x.tree,raw⟩ ∧
      (∀ P, C.picked x P → C.picked ⟨x.tree,raw⟩ P) ∧
      C.height ⟨x.tree,raw⟩ ≤ E.peak := by
  obtain ⟨v,j,h,n',r,fresh,pick,ht,_⟩ := ops.releasing n on cap
  obtain ⟨rfl,rfl⟩ := ops.det h call
  obtain ⟨u,c,h',_,op,_⟩ := ops.release n on cap
  obtain ⟨rfl,rfl⟩ := ops.det h h'
  exact ⟨n',r,frame budget n'.toGood (fx.safe.open op) (fx.marks.copy r.same.marks),
    fresh,pick,ht.trans cap⟩

theorem finish {es : List Event} (budget : DataBound l b)
    (book : E.Book A b w u x r c es) (fx : Frame l E x)
    (picks : ∀ P, r = Route.special P → C.picked x P)
    (on : C.active w.zone x) (cap : C.height x ≤ E.peak)
    (h : E.Finish r x y a) : FinishRun l E r x y a := by
  cases h with
  | cut call => exact .cut call (release ops budget fx book.endstate on cap call).2.2.1
  | @special x v p P y a call j =>
    obtain ⟨n,k,fv,fresh,pick,ht⟩ := release ops budget fx book.endstate on cap call
    rcases book.finished with ⟨e,_⟩ | ⟨Q,e,query⟩
    · cases e
    cases e
    let q : Node t m X := ⟨x.tree,v⟩
    have live : (E.face q).chart.live = (E.face x).chart.live := k.live
    have query' : Query E.data q.tree (E.face q) P true none := by
      refine ⟨?_,k.stopped query.stopped,query.proper,query.long,?_⟩
      · rw [live]; exact query.ready
      · rw [live]; exact query.chosen
    exact .special call fv
      (individual ops budget n.toGood fresh ht (pick P (picks P rfl)) fv query' j)

end FastLDMI.Audit.Dual
