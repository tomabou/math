import FastLDMI.Window.Cache.Pin

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

namespace Warm
variable (u₀ : Warm C z E M q c p κ n P R s y (fun i => (w i).cut))
include u₀

theorem retained_probe (a : z.on (E.hub j)) (r : C.burst j = false)
    (v : s.mode j ≠ .full) (k : ℕ) :
    Probe s.rank k (Roster.now s D) (E.hub j) (family D.hub j) none := by
  intro i b l
  have d := u₀.clean.valid
  have z₁ := u₀.book.same (u₀.book.opens.proper.fix j)
  have e : C.burst (E.hub j) = false := z₁.trans r
  have t := u₀.retained _ a (u₀.all _ a) e
  have k : s.mode (E.hub j) = s.mode j := by rw [← (u₀.book.protect _ r).1];exact
    (State.has_tag (d.shape.star j)).1
  rcases t with ⟨m,x,_⟩|⟨_,h⟩
  · rcases m.1 with ⟨o,_⟩|⟨o,_⟩
    · exact l.2 (pin_clear d x o l.1.1)
    exact v (k.symm.trans o)
  exact v (k.symm.trans h)

theorem distant (a : Archive E D (C.plan z E) g w) (h₀ : E.hub h = h)
    (p₀ : 0 < (w h).cut) :
    (C.plan z E).Distant s h (y.marks.point h) :=
  u₀.stage.toStage.distant u₀.book.ready (a h h₀ p₀).2.2.1
    (u₀.point h).2 u₀.stage.made

theorem before (a : Archive E D (C.plan z E) g w) (p₀ : 0 < (w (E.hub j)).cut)
    (x : i ∈ family D.hub j) (l : 0 < s.stamp i) :
    y.marks.point (E.hub j) < s.stamp i := by
  have r := u₀.distant a (u₀.book.opens.proper.fix j) p₀
  have hi : E.hub i = E.hub j := by rw [← u₀.book.outward i,family_mem.mp x]
  have t : s.vector i i ≠ 0 := by
    have d : s.side i ≠ i := by
      intro e
      have z := u₀.clean.valid.later l
      rw [e] at z
      exact z.elim (fun q => q.not_gt l) (lt_irrefl _)
    simp [State.vector,Scan.col,unitVec,d,Ne.symm d]
  exact lt_of_not_ge fun z => r i ⟨l,z⟩ _ t
    (hi.trans (u₀.book.opens.proper.fix _).symm)

theorem inherited (a : Archive E D (C.plan z E) g w)
    (c₀ : Compass C z E D g keep) (k : keep j = true) (e : D.hub j = j)
    (v : 0 < (w (E.hub j)).cut)
    (r : Probe s.rank (y.marks.point (E.hub j)) (Roster.now s D)
      (E.hub j) (family D.hub j) o) :
    Interval D s g j ⟨y.marks.point (E.hub j),Roster.update g (family D.hub j)
      (E.hub j) y.marks.rep (w (E.hub j)).hit o⟩ := by
  let h := E.hub j
  have f := u₀.book.opens.proper.fix j
  obtain ⟨x,z₀,b,y₀⟩ := a _ f v
  have d := u₀.distant a f v
  have p := u₀.point (E.hub j)
  refine ⟨p.1,fun _ m w => u₀.before a v m w,?_⟩
  refine u₀.book.ready.updated u₀.stage.toStage
    ((b _ x rfl).le.trans (u₀.all _ x)) p.2 y₀ (c₀.suffix _ e k)
    (c₀.anchored _ e k x) ?_ r
  intro i m
  refine ⟨by rw [z₀,mul_zero],?_⟩
  intro l y t u
  have b : E.hub i = E.hub (E.hub j) :=
    (family_mem.mp ((c₀.suffix _ e k).1 m)).trans f.symm
  apply u₀.book.opens.factor_eq x b _ (d _ y _ u)
  intro l
  rcases u₀.book.ordered.cell i l with q|q
  · rw [← q,b,f]
  exact (u₀.book.ordered.passive _ l
    (q ▸ (show z.on (E.hub i) from b.symm ▸ (f.symm ▸ x)))).elim

end Warm

end
end FastLDMI.Gliding
