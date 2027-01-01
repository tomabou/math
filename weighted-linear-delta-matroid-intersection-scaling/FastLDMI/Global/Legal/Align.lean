import FastLDMI.Global.Legal.Trace

/-! # Alignment in the active and released phases -/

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

theorem good_normalize {v : X} (g : E.Good x A b)
    (k : E.views.ok (E.normalize x).out v) (e : E.views.face v = E.face x) :
    E.Normal ⟨(E.normalize x).out,v⟩ A b ∧
      x.tree.Normalized (E.normalize x).out (E.live x) (List.finRange m) := by
  have norm := Tree.normalized g.valid.shape g.valid.odd List.mem_finRange
  refine ⟨⟨⟨k,?_⟩,norm.prune.positive,?_⟩,norm⟩
  · change Valid A b _ (E.views.face v)
    rw [e]
    exact g.valid.shift norm.kept
  · change (E.normalize x).out.Reduced (E.views.face v).chart.live
    rw [e]
    exact norm.reduced

include ops

theorem Access.active_align (g : E.Good x A b) (on : C.active z x)
    (cap : C.height x ≤ E.peak + 2*E.data.M) :
    ∃ y a, E.Align x y a ∧ E.Normal y A b ∧ E.face y = E.face x ∧
      x.tree.Normalized y.tree (E.live x) (List.finRange m) ∧ C.active z y ∧
      C.height y ≤ C.height x ∧ a.physical + C.reserve z y ≤ C.reserve z x + fee*E.data.M := by
  obtain ⟨v,p,h,k,e,on',ht,cost⟩ := ops.align g on cap
  obtain ⟨n,norm⟩ := good_normalize g k e
  exact ⟨_,_,.go h,n,e,norm,on',ht,by
    simpa only [alignClock,Clock.add_physical,Clock.fields,Clock.value,Clock.call,Nat.zero_add]
      using cost⟩

theorem Access.clear_align (g : E.Good x A b) (fresh : C.clear x)
    (room : C.height x ≤ E.peak) :
    ∃ y a, E.Align x y a ∧ E.Normal y A b ∧ E.face y = E.face x ∧
      x.tree.Normalized y.tree (E.live x) (List.finRange m) ∧ C.clear y ∧
      C.height y ≤ C.height x ∧ a.physical ≤ fee*E.n := by
  obtain ⟨v,p,h,k,e,out,h₀,cost⟩ := ops.normalize g fresh room
  obtain ⟨n,norm⟩ := good_normalize g k e
  exact ⟨_,_,.go h,n,e,norm,out,h₀,by
    simpa only [alignClock,Clock.add_physical,Clock.fields,Clock.value,Clock.call,Nat.zero_add]
      using cost⟩

end
end FastLDMI.Numeric.Dispatch.Engine
