import Rank2.Prime.Obstruction

/-! Reduction to additive Naji tests on any induced subgraph where the edge differences are exact. -/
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
variable {c : K}

namespace Two
open scoped Classical
variable {A : Fin m → Prop}

def Induced (W : Cells m K) (A : Fin m → Prop) (i j : Fin m) :=
  A i ∧ A j ∧ Edge W i j

def ExactOn (W : Cells m K) (r t : Fin m → K) (A : Fin m → Prop) :=
  ∀ ⦃i j⦄, A i → A j → Edge W i j → t i - t j = weight W r i j

def WedgesOn (W : Cells m K) (A : Fin m → Prop) :=
  ∀ ⦃i j k⦄, A i → A j → A k → Far W i j → Edge W i k → Edge W j k →
    first W i j k = 0

def label (W : Cells m K) (r t : Fin m → K) (A : Fin m → Prop) (i j : Fin m) :=
  if A i ∧ A j then slot W r i j + (if Edge W i j then t i else 0) else 0

def units (W : Cells m K) (r t : Fin m → K) (A : Fin m → Prop) : Cells m K :=
  fun i j => !![label W r t A i j, 0;
    if Induced W A i j then 1 else 0,
    label W r t A j i + if i ≠ j ∧ ¬Induced W A i j then 1 else 0]

theorem unitP (W : Cells m K) (r t : Fin m → K) (A : Fin m → Prop) (i j : Fin m) :
    P (units W r t A) i j = label W r t A i j := rfl

theorem unitH (W : Cells m K) (r t : Fin m → K) (A : Fin m → Prop) (i j : Fin m) :
    H (units W r t A) i j = if Induced W A i j then 1 else 0 := rfl

theorem unitE : Edge (units W r t A) i j ↔ Induced W A i j := by
  simp [Edge,unitH]

theorem unitF (hi : A i) (hj : A j) : Far (units W r t A) i j ↔ Far W i j := by
  simp [Far,unitH,Induced,Edge,hi,hj]

theorem unitD (hn : Far (units W r t A) i j) : gap (units W r t A) i j = 1 := by
  have hu : ¬Induced W A i j := fun e => (unitE.mpr e) hn.2
  change (label W r t A j i + if i ≠ j ∧ ¬Induced W A i j then 1 else 0) -
    label W r t A j i = 1
  rw [ite_eq_left ⟨hn.1,hu⟩,add_sub_cancel_left]

theorem Induced.sym (e : Induced W A i j) (hw : Standard W) : Induced W A j i :=
  ⟨e.2.1,e.1,hw.back e.2.2⟩

theorem unitStd (hw : Standard W) (ht : (2:K) = 0) :
    Standard (units W r t A) := by
  constructor
  · intro i
    change label W r t A i i =
      label W r t A i i + if i ≠ i ∧ ¬Induced W A i i then 1 else 0
    simp
  · intro i; rfl
  · intro i
    change H (units W r t A) i i = 0
    rw [unitH,ite_eq_right (fun e => e.2.2 (hw.loop i))]
  · intro i j
    change H (units W r t A) j i = - H (units W r t A) i j
    rw [unitH,unitH,negative ht]
    by_cases e : Induced W A i j
    · rw [ite_eq_left e,ite_eq_left (e.sym hw)]
    rw [ite_eq_right e,ite_eq_right (fun e' => e (e'.sym hw))]
  · intro i j e
    have h := unitE.mp e
    change (label W r t A j i + if i ≠ j ∧ ¬Induced W A i j then 1 else 0) =
      label W r t A j i
    simp [h]
  intro i j _
  exact (neg_zero (G := K)).symm

theorem unitized (ht : (2:K) = 0) (hw : Standard W) (he : ExactOn W r t A) :
    Unitized (units W r t A) := by
  refine ⟨by rw [one_add_one_eq_two,ht],?_,fun _ _ h => unitD h⟩
  intro i j e
  obtain ⟨hi,hj,g⟩ := unitE.mp e
  have h := he hi hj g
  rw [weight] at h
  rw [unitH,ite_eq_left (unitE.mp e),unitP,unitP,label,label,ite_eq_left ⟨hi,hj⟩,
    ite_eq_left g,ite_eq_left ⟨hj,hi⟩,ite_eq_left (hw.back g)]
  refine ⟨rfl,?_⟩
  linear_combination h + (slot W r j i + t j)*ht

theorem unitStraight (hs : Straight W) (hw : Standard W) :
    Straight (units W r t A) := by
  constructor
  · intro i j k hn hn' _
    rw [unitD hn,unitD hn']
  intro i j k hn hn' e
  obtain ⟨hj,hk,g⟩ := unitE.mp e
  rw [unitP,unitP,label,label]
  by_cases hi : A i
  · have ha := (unitF hi hj).mp hn
    have hb := (unitF hi hk).mp hn'
    simp [hi,hj,hk,slot,hs.col ha hb g,Edge,hw.noEdge ha.2,hw.noEdge hb.2]
  simp [hi]

theorem unitFirst (ht : (2:K) = 0) (hm : Magnitude W r c)
    (hw : Standard W) (hi : A i) (hj : A j) (hk : A k)
    (hn : Far W i j) (e : Edge W i k) (g : Edge W j k) :
    first (units W r t A) i j k = 0 ↔ first W i j k = 0 := by
  have hw' := unitStd (r := r) (t := t) (A := A) hw ht
  have e' : Induced W A i k := ⟨hi,hk,e⟩
  have g' : Induced W A j k := ⟨hj,hk,g⟩
  have hu := unitD (r := r) (t := t) ((unitF hi hj).mpr hn)
  rw [gap] at hu
  rw [bridge hw' (unitE.mpr e') (unitE.mpr g'),unitH,unitH,
    ite_eq_left e',ite_eq_left g',div_one,div_one,wedge ht hm hw e g hn]
  rw [sub_eq_iff_eq_add.mp hu,unitP,unitP,unitP,unitP,label,label,label,label]
  simp only [hi,hj,hk,and_self,ite_true,hw.back e,hw.back g,
    ite_eq_right (show ¬ Edge W i j from fun h => h hn.2),
    ite_eq_right (show ¬ Edge W j i from fun h => h (hw.noEdge hn.2)),add_zero]
  constructor <;> intro h <;> linear_combination h

theorem unitBad (ht : (2:K) = 0) (hm : Magnitude W r c) (hw : Standard W) :
    Rule.unit.Bad (units W r t A) i j k ↔
      A i ∧ A j ∧ A k ∧ Far W i j ∧ Edge W i k ∧ Edge W j k ∧ first W i j k ≠ 0 := by
  constructor
  · rintro ⟨hn,e,g,h⟩
    obtain ⟨hi,hk,e⟩ := unitE.mp e
    obtain ⟨hj,-,g⟩ := unitE.mp g
    have hn' := (unitF hi hj).mp hn
    exact ⟨hi,hj,hk,hn',e,g,fun a => h ((unitFirst ht hm hw hi hj hk hn' e g).mpr a)⟩
  rintro ⟨hi,hj,hk,hn,e,g,h⟩
  exact ⟨(unitF hi hj).mpr hn,unitE.mpr ⟨hi,hk,e⟩,unitE.mpr ⟨hj,hk,g⟩,
    fun a => h ((unitFirst ht hm hw hi hj hk hn e g).mp a)⟩

end Two

end Rank2.Prime
