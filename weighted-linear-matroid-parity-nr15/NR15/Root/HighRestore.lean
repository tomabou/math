import NR15.Root.HighStrip

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Halo
open Matrix NR53.Phys NR53.Skew NR53.Skew.Hubs NR53.Front NR53.Wedge
variable {F K U H : Type} [Field F] [DecidableEq F] [Fintype U] {n b : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {a : Halo (Fin n) K}
  {z : Cabinet F} {y : Drive F} {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {h : Fin n → Pile F}

theorem Sound.restore (m : a.Sound b R D.B D.c (evalAt n y.1.2))
    (l : OnRoot R y) (q : Peel R (paint n y) (evalAt n y.1.2) h P o) :
    a.Sound b q.hubs q.mat (q.ray D.c) (evalAt n y.1.2) := by
  have e (i : Fin n) : a.color b i = a.color b (Wedge.home R i) :=
    m.cluster _ _ (R.own _).symm
  refine ⟨?_,?_,?_⟩
  · intro i j k
    have d : q.pin i = q.pin j := congrArg Subtype.val k
    exact m.cluster i j ((q.parent i).symm.trans ((congrArg _ d).trans (q.parent j)))
  · intro i j k
    by_contra r
    have u := (q.feasible l i j k).1
    have t : R.ofAxis i ≠ R.ofAxis j := fun w =>
      r (((a.zero).mpr (m.cluster _ _ w)).trans u)
    let p := fun i => evalAt n y.1.2 i
    have f {i' j' : Fin n} (si : a.color b i = a.color b i') (sj : a.color b j = a.color b j')
        (v : p i' ≤ p i) (w : p j' ≤ p j) : D.B i' j' = 0 := by
      by_contra d;apply r
      rw [a.congr si,a.symm _ i' j,a.congr sj,a.symm _ j' i']
      exact (m.tariff _ _ d).trans (add_le_add v w)
    have L : D.B i j = 0 := f rfl rfl le_rfl le_rfl
    apply k
    rw [q.mat_at,Peel.K,Matrix.of_apply,ite_eq_right t,L]
    by_cases c : q.coeff i = 0
    · rw [c,zero_mul,zero_add,add_zero,zero_add]
      by_cases d : q.coeff j = 0
      · rw [d,zero_mul]
      rw [f rfl (e j) le_rfl (q.shear.same _ d).1,mul_zero]
    have h₁ := (q.shear.same _ c).1
    rw [f (e i) rfl h₁ le_rfl]
    by_cases d : q.coeff j = 0
    · simp [d]
    have h₂ := (q.shear.same _ d).1
    simp [f (e i) (e j) h₁ h₂,f rfl (e j) le_rfl h₂]
  intro i t
  by_contra v
  have x : D.c (Wedge.home R i) = 0 := by
    by_contra d; exact v (a.rem_eq (e i).symm (m.tip _ d))
  have y : D.c i = 0 := by by_contra d; exact v (m.tip _ d)
  exact t (by rw [q.ray_at,x,y,mul_zero,zero_add])

theorem Sound.hop (w : Look R z P)
    (m : a.Sound (leftTime z) R D.B D.c (evalAt n z.1.1.1.2)) :
    a.Sound (leftTime (hopBack z)) w.peel.hubs w.peel.mat (w.peel.ray (w.guide.pullRow D.c))
      (evalAt n (hopBack z).1.1.1.2) := by
  have c : a.Sound (leftTime z) (startHubs R z.1.1) D.B D.c (evalAt n z.1.1.1.2) :=
    ⟨m.cluster,m.tariff,m.tip⟩
  have v := c.next w.state.root.scene w.guide D.form w.le w.safe
  change a.Sound (leftTime z - elapsed z) w.parts _ _ w.price at v
  rw [←w.priced] at v
  exact v.restore w.mid w.peel

end Halo
end NR15.Root.High
