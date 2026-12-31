import Rank2.Prime.Equations

/-! A scalar transfer represented in a standard chart on a fixed support. Losing the chart equations on that support certifies a nonzero restriction. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}

theorem Standard.swap (hw : Standard W) (i j : Fin m) : H W j i = -H W i j :=
  hw.skew i j

theorem Standard.reverse (hw : Standard W) (he : Edge W i j) :
    R W i j = P W j i := hw.rev i j he

theorem Standard.opposite (hw : Standard W) (he : Edge W i j) :
    Q W j i = -Q W i j := hw.opp i j he

theorem Standard.noEdge (hw : Standard W) (he : H W i j = 0) :
    H W j i = 0 := by rw [hw.swap i j,he,neg_zero]

theorem Standard.locked_iff (hw : Standard W) :
    Locked W i j ↔ gap W i j ≠ 0 ∨ gap W j i ≠ 0 := by
  rw [Locked,hw.defect_eq,hw.defect_eq]

structure Silent (W : Cells m K) (s : Support m) : Prop where
  standard : Standard W
  witness : ∃ (a : Left m K) (C : Mid m K) (b : Right m K) (F G : Frames m K)
    (t : Fin m → K), Framed a b s F G ∧ Vanishes a C b s t ∧ cells F C G = W

theorem silent (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m))
    (hv : Vanishes a C b s t) : Silent (clean (Rect.normal a C b)) s := by
  have hf := hl.framed ha
  obtain ⟨C',he,hh⟩ := adjust hf C
  exact ⟨standard hf hl, _,_,_,_,_,_,hf.restrict s,(hh s t).mpr hv,he⟩

theorem Silent.first_zero (hw : Silent W s) (hi : s i = true) (hj : s j = true)
    (hk : s k = true) (hd : Locked W i j) : first W i j k = 0 := by
  obtain ⟨a,C,b,F,G,t,hf,hv,he⟩ := hw.witness
  exact (forced hf hv hw.standard he hi hj hk hd).1

theorem Silent.second_zero (hw : Silent W s) (hi : s i = true) (hj : s j = true)
    (hk : s k = true) (hd : Locked W i j) : second W i j k k = 0 := by
  obtain ⟨a,C,b,F,G,t,hf,hv,he⟩ := hw.witness
  exact (forced hf hv hw.standard he hi hj hk hd).2

theorem Silent.mixed_zero (hw : Silent W s) (hi : s i = true) (hj : s j = true)
    (hk : s k = true) (hl : s l = true) (hd : Locked W i j) :
    second W i j k l + second W i j l k = 0 := by
  obtain ⟨a,C,b,F,G,t,hf,hv,he⟩ := hw.witness
  exact forced_pair hf hv he hi hj hk hl hd

theorem Silent.sum_zero (hw : Silent W s) (hi : s i = true) (hj : s j = true)
    (hk : s k = true) (hn : H W i j = 0) : first W i j k + first W j i k = 0 := by
  obtain ⟨a,C,b,F,G,t,hf,hv,he⟩ := hw.witness
  obtain ⟨S,hr⟩ := ray C (pin k)
  have hf₁ := hr.hit a b i j
  have hf₂ := hr.hit a b j i
  have hh := hf₁.add hf₂
  rw [linear_eq hf hi hj hk hw.standard he hn,
    linear_eq hf hj hi hk hw.standard he (hw.standard.noEdge hn)] at hh
  rw [pin_eq] at hr
  have hx := hr.moved hv (fun p hp => by
    simp [show p ≠ k from fun e => by subst p; simp [hk] at hp])
  exact (hh.vanishing (hx.mixed hi hj)).2.1

end Rank2.Prime
