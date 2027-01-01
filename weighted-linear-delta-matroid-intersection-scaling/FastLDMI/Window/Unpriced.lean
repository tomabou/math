import FastLDMI.Window.Bands

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan Polar Bundle Arbor Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] {h i j k : V} {B : Matrix V V K}
  {L M : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K} {θ : ℤ} {x y : Store V K} {d : Decision V K}
  {u : ℤ} {f g : V → K} {t : Finset V} {z : Trace (H V)}

theorem quiescent (w : Tier.Move P Y x L d u θ) {c : ℤ}
    (p : Plan x.m x.B t x.q c d) (r : Lowering x d z)
    (i j y : H V) (a : z.on i)
    (v : (display (stage P.mate x d u) t).hub y = (display (stage P.mate x d u) t).hub i)
    (b : ¬z.on j) (l : ¬z.on y) :
    (display (stage P.mate x d u) t).B j y = 0 := by
  cases i with
  | inr i => exact (r.right _ a).elim
  | inl i =>
    rcases j with j|j <;> rcases y with y|y
    · have h : rename x d y = rename x d i := by
        by_contra n
        simp only [display,stage,problem,Motion.head] at v
        split_ifs at v <;> grind
      have e : d.mode y = d.mode i := w.same (w.rename_iff.mp h)
      have t₁ : d.step x.m i = -1 := (d.step_neg ..).mpr ((r.left _).mp a)
      have t₂ : d.step x.m j ≠ -1 := fun k => b ((r.left _).mpr ((d.step_neg ..).mp k))
      have t₃ : d.step x.m y ≠ -1 := fun k => l ((r.left _).mpr ((d.step_neg ..).mp k))
      have t₄ : d.step x.m y = 1 := by
        have k := d.options x.m y
        have z₀ := (d.step_zero x.m i)
        have t₅ := (d.step_zero x.m y)
        rw [e] at t₅
        have n : d.step x.m y ≠ 0 := fun h => (show d.step x.m i ≠ 0 by omega) (z₀.mpr (t₅.mp h))
        omega
      change tight (d.next x.m x.q u) (d.outer x.B) j y = 0
      rw [tight_apply]
      split
      · rename_i q
        by_contra f
        have k := p.graded.transport p.bound (d.outside f).2
        have h₀ := w.time.positive
        have g := d.options x.m j
        simp only [Decision.next,Pi.neg_apply,t₄,mul_one] at q k
        rcases g with l|l|l <;> rw [l] at q <;> simp at q <;> omega
      rfl
    all_goals rfl

theorem opens (w : Tier.Move P Y x L d u θ) {c : ℤ}
    (p : Plan x.m x.B t x.q c d) (r : Lowering x d z)
    (v : z.Ordered (display (stage P.mate x d u) t)) :
    let y := stage P.mate x d u
    z.Opens (display y t) (display (release y) t) (drift y) := by
  have g := arrival w p
  refine ⟨g.before,g.after,rfl,quiescent w p r,?_,?_,g.factor⟩
  · intro i j a e n
    obtain ⟨_,_,_,m,b,k,_⟩ := g.crossing n
    exact (e.symm.trans k).trans (g.secondary v (r.covers w) m b (e.symm.trans k) a).symm
  intro i n
  obtain ⟨_,_,_,m,b,k,y⟩ := g.crossing n
  exact ⟨by rw [k]; exact Ne.symm y, fun u => y (g.secondary v (r.covers w) m b k u)⟩

end
end FastLDMI.Gliding
