import Rank2.Internal.PulseRaw
import Rank2.Prime.Four

/-! Two successive formal motions give the mixed coefficient even in
characteristic two. No arbitrary-direction hypothesis is needed. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Pulse
open Cut (src snk line column Row Col)
open Rank2.Prime (P Q H R Edge Far gap Standard clean feedback Silent Locked)
open Transfer Pencil Bridge
open scoped Matrix
variable {m : ℕ} {K : Type} [Field K] {W Z : Cells m K} {i j k l : Fin m}
    {s u x y : K} {F G F' G' : Frames m K} {f : Fin m → Row K}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {M D E T : Mat2 K}
open Rank2.Prime (Full Half Balanced Positive Ray Ext inc ind point AM At Taylor)
variable {L : Type} [Field L] {D : Cells m L} {g : K →+* L}
open Rank2.Prime (lhs rhs mid upper lower newCells at_framed at_cells at_defect
    first second linearTerm squareTerm)
variable {U : Mid m (Ext K)} {t : Fin m → K}

set_option maxHeartbeats 1200000 in
theorem mixedTerm (hr : Ray C (pin k) U)
    (h : linearTerm (lhs a C U) (mid C U) (rhs b C U) i j (pin l) () () = 0) :
    squareTerm a C b i j (pin k) (pin l) () () +
    squareTerm a C b i j (pin l) (pin k) () () = 0 := by
  have t₁ := ((((((hr.left a).mul_right (pin l)).mul hr.center).mul_right (pin i)).mul
    hr.center).mul_right (pin j)).mul (hr.right b)
  have t₂ := ((((((hr.left a).mul_right (pin i)).mul hr.center).mul_right (pin l)).mul
    hr.center).mul_right (pin j)).mul (hr.right b)
  have t₃ := ((((((hr.left a).mul_right (pin i)).mul hr.center).mul_right (pin j)).mul
    hr.center).mul_right (pin l)).mul (hr.right b)
  have ht := ((t₁.add t₂).add t₃) () ()
  simp only [Rank2.Prime.pin_map] at ht
  have hu := (ht.vanishing h).2.1
  unfold squareTerm
  simp only [Matrix.add_mul,← Matrix.mul_assoc,Matrix.add_apply] at hu ⊢
  exact (show _ = _ from by abel).trans hu

structure Rigid (W : Cells m K) : Prop where
  silent : Silent W (Support.all m)
  prime : Naji.Prime (Edge W)
  marked : ¬Rank2.Prime.Balanced W

namespace Rigid
variable (h : Rigid W)
include h

theorem standard : Standard W := h.silent.standard

theorem kind : Full W ∨ Half W := classify h.silent h.prime h.marked

theorem lift (g : K →+* L) : Rigid (Pulse.lift g W) :=
  ⟨lift_silent g h.silent,by rw [lift_edge]; exact h.prime,(to_lift _ _).active h.marked⟩

theorem stable (hm : Turn Z W k) (hz : Silent Z (Support.all m)) (hi : Includes W Z) :
    Rigid Z ∧ Edge Z = Edge W ∧ Includes Z W := by
  have hh := forward h.prime h.standard hz hm hi h.kind
  exact ⟨⟨hz,by rw [hh.1]; exact h.prime,hi.active h.marked⟩,hh⟩

theorem terms (he : H W i j = 0) (k) : first W i j k = 0 ∧ second W i j k k = 0 := by
  obtain ⟨a,C,b,F,G,t,hf,hv,hh⟩ := h.silent.witness
  have hu := raw_terms (i := i) (j := j) hf hv (by rw [hh,clean_eq h.standard]; exact h.prime)
    (by rw [hh,clean_eq h.standard]; exact h.marked) (by rw [hh,clean_eq h.standard]; exact he) k
  rw [Rank2.Prime.linear_eq hf rfl rfl rfl h.standard hh he,
    Rank2.Prime.square_eq hf rfl rfl rfl rfl hh] at hu
  exact hu

theorem mixed (he : H W i j = 0) (k l) : second W i j k l + second W i j l k = 0 := by
  obtain ⟨a,C,b,F,G,t,hf,hv,hh⟩ := h.silent.witness
  obtain ⟨U,hr⟩ := Rank2.Prime.ray C (pin k)
  have hu := mixedTerm hr (twice (i := i) (j := j) hr hf hv
    (by rw [hh,clean_eq h.standard]; exact h.prime) (by rw [hh,clean_eq h.standard]; exact h.marked)
    (by rw [hh,clean_eq h.standard]; exact he) l)
  rw [Rank2.Prime.square_eq hf rfl rfl rfl rfl hh,
    Rank2.Prime.square_eq hf rfl rfl rfl rfl hh] at hu
  exact hu

theorem first_zero (he : H W i j = 0) (k) : first W i j k = 0 := (h.terms he k).1

theorem third_zero (he : H W i j = 0) (e : Edge W i k) (f : Edge W k j) :
    Rank2.Prime.third W i j k = 0 :=
  Rank2.Prime.eq_three h.standard he e f (h.first_zero he k) (h.terms he k).2

theorem components (hn : H W i j = 0) (hn' : H W i k = 0) (e : Edge W j k) :
    P W j i = P W k i ∧ R W i j = R W i k :=
  ⟨(Rank2.Prime.invariant_P e (h.standard.noEdge hn')
    (h.first_zero (h.standard.noEdge hn) k)).symm,
   (Rank2.Prime.invariant_R (h.standard.back e) hn' (h.first_zero hn k)).symm⟩

theorem fourth_zero (he : H W i j = 0) (e : Edge W i k) (f : Edge W l j)
    (ha : H W i l = 0) (hb : H W k j = 0) :
    Rank2.Prime.fourth W i j k l = 0 := by
  obtain ⟨hp,hs⟩ := h.components (h.standard.noEdge he) (h.standard.noEdge hb) e
  obtain ⟨hq,hr⟩ := h.components he ha (h.standard.back f)
  have hv := h.mixed he k l
  rw [Rank2.Prime.mixed_formula h.standard e f he ha hb hp.symm hq.symm hr.symm hs.symm,
    h.first_zero ha,h.first_zero hb,h.first_zero (h.standard.noEdge ha),
    h.first_zero (h.standard.noEdge hb)] at hv
  simp only [mul_zero,add_zero] at hv
  exact (mul_eq_zero.mp hv).resolve_left (mul_ne_zero e f)

end Rigid
end Rank2.Internal.Pulse
