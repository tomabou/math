import Rank2.Internal.Origin
import Rank2.Internal.State

/-! Energy identity. Summing an alternating kernel works in characteristic
two as well. No inversion of a variable or diagonal feedback is required. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Transfer Pencil
variable {K : Type} [Field K] {m : ℕ} {s : Support m}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {F G : Frames m K}
    {x : Fin m → K} {u : State m K} {W : Cells m K}

def offset (W : Cells m K) (u : State m K) (j : Fin m) : K :=
  delta W j * u j 0 () - W j j 0 1 * u j 1 ()

def energy (W : Cells m K) (u : State m K) (i j : Fin m) : K :=
  u i 0 () * (W i j 1 0 * u j 0 () + W i j 1 1 * u j 1 ()) -
  u i 1 () * (W i j 0 0 * u j 0 () + W i j 0 1 * u j 1 ()) -
  u i 1 () * offset W u j

theorem sum_skew {I : Type} [Fintype I] [LinearOrder I] (f : I → I → K)
    (h : ∀ i, f i i = 0) (d : ∀ i j, f i j + f j i = 0) :
    ∑ i, ∑ j, f i j = 0 := by
  let g := fun i j => if i < j then f i j else 0
  have e (i j : I) : f i j = g i j - g j i := by
    rcases lt_trichotomy i j with hlt | he | hgt
    · simp [g,hlt,not_lt.mpr hlt.le]
    · subst j; simp [h]
    · simp [g,hgt,not_lt.mpr hgt.le,eq_neg_of_add_eq_zero_left (d i j)]
  simp_rw [e,Finset.sum_sub_distrib]
  rw [Finset.sum_comm,sub_self]

theorem Balanced.energy_diag (h : Balanced W s) (hu : StateOn s u) (i : Fin m) :
    energy W u i i = 0 := by
  cases hi : s i
  · simp [energy,hu i hi]
  · rw [energy,offset,delta,h.diag i hi]; ring

theorem Balanced.energy_skew (h : Balanced W s) (hu : StateOn s u) (i j : Fin m) :
    energy W u i j + energy W u j i = 0 := by
  cases hi : s i
  · simp [energy,offset,hu i hi]
  cases hj : s j
  · simp [energy,offset,hu j hj]
  have he := h.equal i j hi hj
  have hf := h.equal j i hj hi
  have hg := h.cancel i j hi hj
  unfold defect at he hf
  unfold skewDefect at hg
  simp only [energy, offset, h.skew i j hi hj]
  linear_combination (u i 0 () * u j 1 ()) * he + (u j 0 () * u i 1 ()) * hf -
    (u j 1 () * u i 1 ()) * hg

theorem Balanced.energy_sum (h : Balanced W s) (hu : StateOn s u) :
    ∑ i, ∑ j, energy W u i j = 0 :=
  sum_skew _ (h.energy_diag hu) (h.energy_skew hu)

theorem Framed.energy_row (hf : Framed a b s F G) (h : Resolves C (scales x) S)
    (hx : Supported s x) (i : Fin m) :
    let u := state G (S*b)
    let W := cells F C G
    ∑ j, energy W u i j = u i 1 () * (1 - ∑ j, offset W u j) := by
  dsimp only
  simp only [energy, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h₀ := hf.state_eq h hx i 0
  have h₁ := hf.state_eq h hx i 1
  simp only [ite_true,ite_false,show (1:Fin 2) ≠ 0 by decide,zero_add] at h₀ h₁
  linear_combination
    (∑ j, (cells F C G i j 1 0 * state G (S*b) j 0 () +
      cells F C G i j 1 1 * state G (S*b) j 1 ())) * h₀ -
    (1 + ∑ j, (cells F C G i j 0 0 * state G (S*b) j 0 () +
      cells F C G i j 0 1 * state G (S*b) j 1 ())) * h₁

theorem Framed.energy_sum (hf : Framed a b s F G) (h : Resolves C (scales x) S)
    (hx : Supported s x) :
    (∑ i, ∑ j, energy (cells F C G) (state G (S*b)) i j) =
      (a * S * b) () () * (1 - ∑ j, offset (cells F C G) (state G (S*b)) j) := by
  simp_rw [hf.energy_row h hx]
  rw [← Finset.sum_mul,Matrix.mul_assoc,hf.scalar_output (On.solve h hx b)]


theorem offset_origin (t : Fin m → K) (C : Mid m K) (F G : Frames m K) (b : Right m K)
    (s : Support m) :
    let f := liftHom m K
    let W := cells (mapFrames f F) (C.map f) (mapFrames f G)
    let u := state (mapFrames f G) (res (C.map f) (displacement s t) * b.map f)
    1 - ∑ j, offset W u j ≠ 0 := by
  dsimp only
  let f := liftHom m K
  have hs := (res_origin C s t).mul (MatAt.const t b)
  rw [Matrix.zero_mul] at hs
  have hu (i : Fin m) (p : Fin 2) :
      At t (state (mapFrames f G) (res (C.map f) (displacement s t) * b.map f) i p ()) 0 := by
    have hc : MatAt t (col (res (C.map f) (displacement s t) * b.map f) i) 0 :=
      fun q u => hs (i,q) u
    have he := (MatAt.const t (G i)).mul hc
    rw [Matrix.mul_zero] at he
    exact he p ()
  have hd (j : Fin m) : At t
      (offset (cells (mapFrames f F) (C.map f) (mapFrames f G))
         (state (mapFrames f G) (res (C.map f) (displacement s t) * b.map f)) j) 0 := by
    rw [offset,delta,cells_map]
    have ha := ((At.const t (cells F C G j j 1 1)).sub (At.const t (cells F C G j j 0 0))).mul
      (hu j 0)
    have hb := (At.const t (cells F C G j j 0 1)).mul (hu j 1)
    simpa only [mul_zero,sub_zero,Matrix.map_apply] using ha.sub hb
  apply ((At.one t).sub (At.sum Finset.univ (fun i _ => hd i))).ne_zero
  simp

theorem Framed.vanishes (hf : Framed a b s F G) (hb : Balanced (cells F C G) s)
    (t : Fin m → K) : Vanishes a C b s t := by
  let f := liftHom m K
  have hr := of_regular (disp_regular C s t)
  have hh := (hf.map f).energy_sum hr (disp_supported s t)
  have hz := (hb.map f).energy_sum
    ((On.solve hr (disp_supported s t) (b.map f)).state (mapFrames f G))
  rw [hh,scales_disp] at hz
  unfold Vanishes
  ext r c
  cases r
  cases c
  exact (mul_eq_zero.mp hz).resolve_right (offset_origin t C F G b s)

theorem Local.complete (hl : Local a C b s) (ha : Active a b s) (hc : Complete a C b s)
    (t : Fin m → K) : Vanishes a C b s t :=
  (hl.framed ha).vanishes ((hl.framed ha).balanced hl hc) t

end Rank2.Internal
