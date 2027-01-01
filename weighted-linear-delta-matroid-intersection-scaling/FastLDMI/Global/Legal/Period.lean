import FastLDMI.Global.Legal.Loop

/-! # A complete period conserves the bound needed at its successor -/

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

theorem Access.period (n : E.Normal x A b) (ready : C.clear x)
    (room : E.Room A b C x) (pos : 0 < (E.live x).card) :
    ∃ y a p, E.Segment A b x y a p ∧ C.clear y ∧ E.Room A b C y ∧
      a.physical ≤ 7*fee*weight E.n E.data.M u p := by
  obtain ⟨base,v,a,q,h,j,l,t,g,f,b,on,h₀,k₀⟩ :=
    ops.opening s n pos ready (room.current n.toGood)
  obtain ⟨w,r,c,es,book,pick,on',cap,h₁,k₁⟩ :=
    ops.loop s g (room.within j pos _) on (h₀.trans (Nat.le_add_right ..))
  obtain ⟨y,d,run,normal,out,clear,h₂,k₂⟩ := ops.finish book on' cap pick
  have step := Segment.run n pos h j l t g f b book run normal out
  refine ⟨_,_,_,step,clear,room.next step ?_,?_⟩
  · simp only [Bill.add_spent]
    omega
  simp only [Clock.add_physical,weight,Nat.mul_add,Nat.mul_assoc 7] at *
  rw [Nat.mul_assoc 2] at k₀
  rw [Nat.mul_assoc 5] at k₂
  omega

theorem Access.rounds (ok : E.Normal x A b) (ready : C.clear x)
    (room : E.Room A b C x) :
    ∃ y a ps, E.Journey A b x y a ps ∧ C.clear y ∧
      a.physical ≤ 7*fee*(ps.map (weight E.n E.data.M u)).sum := by
  suffices go : ∀ k, ∀ x, E.Normal x A b → C.clear x → E.Room A b C x → E.measure x < k →
      ∃ y a ps, E.Journey A b x y a ps ∧ C.clear y ∧
        a.physical ≤ 7*fee*(ps.map (weight E.n E.data.M u)).sum from
    go _ x ok ready room (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro x n f h i; omega
  | succ k ih =>
    intro x n f h i
    by_cases done : E.live x = ∅
    · exact ⟨_,_,_,.done x n done,f,by simp [checks,Clock.value,Clock.fields]⟩
    obtain ⟨v,a,p,step,clear,room,cost⟩ :=
      ops.period s n f h (card_pos.mpr (nonempty_iff_ne_empty.mpr done))
    have lt := step.decreases
    obtain ⟨y,c,ps,q,clean,k₀⟩ := ih v step.normal clear room (by omega)
    refine ⟨_,_,_,.more step q,clean,?_⟩
    simp only [checks,Clock.add_physical,Clock.value,Clock.fields,List.map_cons,
      List.sum_cons,Nat.mul_add]
    omega

end
end FastLDMI.Numeric.Dispatch.Engine
