import NR15.Tariff.Cost
import NR15.Root.HighRestore

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Halo
open Matrix NR53.Phys NR53.Skew NR53.Skew.Hubs NR53.Front NR53.Wedge NR15.Ridge
variable {F K U H : Type} [Field F] [DecidableEq F] [Fintype U] {n Q : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {a : Halo (Fin n) K}
  {z z' : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {φ : Set (Fin n) → ℕ} {i j : Fin n}

def area (a : Halo (Fin n) K) (k : K) : Set (Fin n) :=
  {i | 0 < a.level i ∧ a.site i = k}

def Limited (a : Halo (Fin n) K) (φ : Set (Fin n) → ℕ) (Q : ℕ) :=
  ∀ i, 0 < a.level i → ∀ C ⊆ a.area (a.site i), φ C ≤ Q

theorem Sound.illuminated (w : Look R z P)
    (m : a.Sound (leftTime z) R D.B D.c (evalAt n z.1.1.1.2))
    (e : w.guide.stage.level i = 2) :
    0 < a.level i ∧ Balance.part (deck n (hopBack z)).pin i ⊆ a.area (a.site i) := by
  have c : a.Sound (leftTime z) (startHubs R z.1.1) D.B D.c (evalAt n z.1.1.1.2) :=
    ⟨m.cluster,m.tariff,m.tip⟩
  have l : leftTime z ≤ a.level i := c.active w.state.root.scene w.guide
    (fun d => w.res.inactive d ((w.guide.hot _).mp e))
  refine ⟨w.positive.trans_le l,?_⟩
  intro j u
  have d : currentPin n (hopBack z) j = currentPin n (hopBack z) i := u
  rw [(printed w.next.root.data).1] at d
  have b : w.peel.pin j = w.peel.pin i := d
  have v : w.parts.ofAxis j = w.parts.ofAxis i :=
    (w.peel.parent j).symm.trans ((congrArg _ b).trans (w.peel.parent i))
  have k : w.res.together (R.ofAxis j) (R.ofAxis i) :=
    w.guide.group.mp (w.guide.joined.mp (congrArg Subtype.val v))
  have r := (c.frozen w.state.root.scene).shared (E:=w.res) (i:=j) (j:=i) k
  refine ⟨w.positive.trans_le (a.rem_eq r.symm l),?_⟩
  simp only [color,Prod.mk.injEq] at r
  have q : 0 < a.rem (leftTime z) i := by unfold rem;have := w.positive;omega
  have g := r.2.2
  rw [r.2.1,ite_eq_left q,ite_eq_left q,Option.some.injEq] at g
  exact g

theorem Sound.raise (w : Look R z P) (m : a.Sound (leftTime z) R D.B D.c (evalAt n z.1.1.1.2))
    (h : ∀ i, TrueDepth (piles n z i)) (l : a.Limited φ Q) (i : Fin n) :
    Meter.value φ (deck n (hopBack z)) i ≤ Meter.value φ (deck n z) i + elapsed z * Q := by
  letI : Fintype H := Fintype.ofInjective R.hub (Function.LeftInverse.injective R.own)
  by_cases e : w.guide.stage.level i = 2
  · obtain ⟨x,y⟩ := m.illuminated w e
    exact (Balance.hot w (both w h) e φ).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (l i x _ y)) _)
  exact (Balance.cold w (both w h) e φ).trans (Nat.le_add_right ..)

theorem Sound.fare (v : Front.Walk R z P z')
    (m : a.Sound (leftTime z) R D.B D.c (evalAt n z.1.1.1.2))
    (h : ∀ i, TrueDepth (piles n z i)) (l : a.Limited φ Q) (i : Fin n) :
    Meter.value φ (deck n z') i ≤ Meter.value φ (deck n z) i + leftTime z * Q := by
  induction v with
  | stop _ _ => exact Nat.le_add_right ..
  | @step _ _ _ _ _ z v _ w _ ih =>
    have k := ih (m.hop w) (StepView.next_depth w h)
    rw [Look.spent] at k
    have f := Nat.sub_add_cancel w.le
    have g := congrArg (fun u => u * Q) f
    rw [add_mul] at g
    have := m.raise w h l i
    omega

theorem Sound.paid (v : Front.Walk R z P z')
    (m : a.Sound (leftTime z) R D.B D.c (evalAt n z.1.1.1.2)) :
    Respects a.d z' := by
  induction v with
  | @stop _ _ _ _ _ _ z _ u h =>
    obtain ⟨x,y⟩ := printed u.root.data
    rw [h] at m
    constructor
    · intro i j w
      rw [x] at w
      have e := (a.zero).mpr (m.cluster i j ((home_iff _ _ _).mp w))
      rw [a.fixed] at e
      exact le_antisymm e (a.d.nn ..)
    intro i j w
    rw [y] at w
    simpa only [a.fixed] using m.tariff i j w
  | step w _ ih => exact ih (m.hop w)

end Halo
end NR15.Root.High
