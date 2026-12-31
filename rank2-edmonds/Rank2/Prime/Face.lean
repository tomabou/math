import Rank2.Prime.Spread
import Rank2.Prime.Shadow
import Rank2.Internal.PulseTriangle
import Rank2.Internal.PulseMixed

/-! Comparing triangle and induced-path constraints with a silent table. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}
variable {f g r u v w : Fin m → K} {Z : Cells m K}

open scoped Matrix
variable {p q : Fin m → Fin m}

theorem identity (hs : Silent W (Support.all m)) (hf : Full W)
    (hg : Naji.Prime (Edge W)) (h : Far W k l)
    (e : Edge W i k) (f : Edge W j k) (g : Edge W i j) : Pulse.Id W i j k l := by
  obtain ⟨v,hv,ht⟩ := Pulse.triangle hs hf hg
    (fun hh => hg.symm (show Edge W l k from hh l h.1.symm) h.2) e f g
  obtain ⟨ha,hb⟩ := hs.spread hf hg h hv
  constructor
  · rw [ha]; exact ht.fst
  rw [hb]; exact ht.snd

structure Face (W : Cells m K) (p : Fin m → Fin m) (A : Set (Fin m)) : Prop where
  third : ∀ ⦃i j k⦄, i ∈ A → j ∈ A → k ∈ A → Edge W i k → Edge W k j →
    Far W i j → Prime.third W i j k = 0
  pulse : ∀ ⦃i j k⦄, i ∈ A → j ∈ A → k ∈ A → Edge W i k → Edge W k j →
    Edge W i j → Pulse.Id W i j k (p k)
  fourth : ∀ ⦃i j k l⦄, i ∈ A → j ∈ A → k ∈ A → l ∈ A → Edge W i k → Edge W l j →
    Locked W i j → H W i l = 0 → H W k j = 0 → Prime.fourth W i j k l = 0

variable {A : Set (Fin m)}

theorem face (hs : Pulse.Rigid W) (hp : ∀ i, Far W i (p i)) : Face W p A := by
  refine ⟨fun _ _ _ _ _ _ e f h => hs.third_zero h.2 e f,?_,
    fun _ _ _ _ _ _ _ _ e f h => hs.fourth_zero (hs.standard.absent h) e f⟩
  intro i j k _ _ _ e f g
  rcases hs.kind with hf|hh
  · exact identity hs.silent hf hs.prime (hp k) e (hs.standard.back f) g
  exact (g (hh.shared e (hs.standard.back f) (hs.prime.ne g)).2).elim

def deltaQ (W Z : Cells m K) (i j : Fin m) := Q W i j - Q Z i j

theorem Match.third (hm : Match W Z) (h : Prime.third W i j k = 0)
    (ht : Prime.third Z i j k = 0) :
    deltaQ W Z i j = deltaQ W Z i k + deltaQ W Z k j := by
  simp only [Prime.third,sigma,hm.right,hm.h,hm.p] at h ht
  unfold deltaQ
  linear_combination h - ht

theorem Match.fourth (hm : Match W Z) (h : Prime.fourth W i j k l = 0)
    (ht : Prime.fourth Z i j k l = 0) :
    deltaQ W Z i j - deltaQ W Z i l = deltaQ W Z k j - deltaQ W Z k l := by
  simp only [Prime.fourth,sigma,hm.right,hm.h] at h ht
  unfold deltaQ
  linear_combination h - ht

theorem det_eq (W : Cells m K) (i j : Fin m) :
    (W i j).det = P W i j * R W i j - Q W i j * H W i j := Matrix.det_fin_two ..

set_option maxHeartbeats 500000 in
theorem Match.pulse (hm : Match W Z) (hw : Standard W)
    (hz : Standard Z) (e : Edge W i k) (f : Edge W j k)
    (h : Pulse.Id W i j k l) (ht : Pulse.Id Z i j k l) :
    deltaQ W Z i j = deltaQ W Z i k + deltaQ W Z k j := by
  have hu := h.snd
  have hv := ht.snd
  apply mul_left_cancel₀ (mul_ne_zero e f)
  simp only [Pulse.quad,path_eq,det_eq,←hm.right,←hm.h,←hm.p,hw.swap i k] at hu hv
  have ha := hw.opposite f
  have hb := (show Standard Z → Q Z k j = -Q Z j k from fun hz => hz.opposite (by
    rw [←hm.edges]; exact f))
  unfold deltaQ
  linear_combination hv - hu + H W i k * H W j k * (hb hz - ha)

theorem Match.diag (hw : Standard W) (hz : Standard Z) (i : Fin m) : deltaQ W Z i i = 0 :=
  by rw [deltaQ,hw.zeroQ,hz.zeroQ,sub_zero]

theorem Match.reverse (hm : Match W Z) (hw : Standard W) (hz : Standard Z) (e : Edge W i j) :
    deltaQ W Z j i = -deltaQ W Z i j := by
  rw [deltaQ,deltaQ,hw.opposite e,hz.opposite (show Edge Z i j from by rw [←hm.edges]; exact e)]
  ring

structure Compare (W Z : Cells m K) (p : Fin m → Fin m) (A : Set (Fin m)) : Prop where
  points : Face W p A
  shadow : Face Z p A
  left : Standard W
  right : Standard Z
  same : Match W Z

namespace Compare
variable (h : Compare W Z p A)
include h

theorem skew (e : Edge W i j) : deltaQ W Z j i = -deltaQ W Z i j :=
  h.same.reverse h.left h.right e

theorem along (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A) (e : Edge W i k) (f : Edge W k j) :
    deltaQ W Z i j = deltaQ W Z i k + deltaQ W Z k j := by
  have e' : Edge Z i k := by rw [←h.same.edges]; exact e
  have f' : Edge Z k j := by rw [←h.same.edges]; exact f
  by_cases a : Edge W i j
  · have a' : Edge Z i j := by rw [←h.same.edges]; exact a
    exact h.same.pulse h.left h.right e (h.left.back f)
      (h.points.pulse hi hj hk e f a) (h.shadow.pulse hi hj hk e' f' a')
  by_cases b : i = j
  · subst j
    rw [Match.diag h.left h.right,h.skew e,add_neg_cancel]
  have u : Far W i j := ⟨b,not_not.mp a⟩
  have u' : Far Z i j := by rw [←h.same.far]; exact u
  exact h.same.third (h.points.third hi hj hk e f u) (h.shadow.third hi hj hk e' f' u')

theorem locked (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A) (hl : l ∈ A)
    (e : Edge W i k) (f : Edge W l j) (a : Locked W i j)
    (u : H W i l = 0) (v : H W k j = 0) :
    deltaQ W Z i j - deltaQ W Z i l = deltaQ W Z k j - deltaQ W Z k l := by
  have a' : Locked Z i j := by
    simp only [Locked,h.right.defect_eq,h.left.defect_eq,h.same.d] at a ⊢
    exact a
  rw [h.same.edges] at e f
  rw [h.same.h] at u v
  have hv := h.shadow.fourth hi hj hk hl e f a' u v
  rw [←h.same.edges] at e f
  rw [←h.same.h] at u v
  exact h.same.fourth (h.points.fourth hi hj hk hl e f a u v) hv

end Compare

end Rank2.Prime
