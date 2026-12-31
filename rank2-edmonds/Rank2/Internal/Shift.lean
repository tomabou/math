import Rank2.Internal.Displacement

/-! Restriction and recentering identities for a scalar transfer. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Transfer Pencil
variable {K L : Type} [Field K] [Field L] {m : ℕ} {s w : Support m} {t : Fin m → K}
    {a : Left m K} {b : Right m K} {C X Y S : Mid m K} {x y : Fin m → K}

theorem resolves_map (h : Resolves C X S) (f : K →+* L) :
    Resolves (C.map f) (X.map f) (S.map f) := by
  constructor
  · simpa only [Matrix.map_add f (map_add f),Matrix.map_mul] using
      congrArg (fun Z => Z.map f) h.left
  · simpa only [Matrix.map_add f (map_add f),Matrix.map_mul] using
      congrArg (fun Z => Z.map f) h.right

theorem advance_map (C S : Mid m K) (f : K →+* L) :
    (advance C S).map f = advance (C.map f) (S.map f) := by
  simp only [advance,Matrix.map_add f (map_add f),Matrix.map_mul]

theorem moveL_map (C S : Mid m K) (a : Left m K) (f : K →+* L) :
    (moveL C S a).map f = moveL (C.map f) (S.map f) (a.map f) := by
  simp only [moveL,Matrix.map_add f (map_add f),Matrix.map_mul]

theorem moveR_map (C S : Mid m K) (b : Right m K) (f : K →+* L) :
    (moveR C S b).map f = moveR (C.map f) (S.map f) (b.map f) := by
  simp only [moveR,Matrix.map_add f (map_add f),Matrix.map_mul]

theorem factor (h : Resolves C X S) (Y : Mid m K) :
    (1-C*X) * (1-advance C S * Y) = 1-C*(X+Y) := by
  have e : advance C S = (1+C*S)*C := by rw [advance, Matrix.add_mul,Matrix.one_mul]
  rw [e,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,← Matrix.mul_assoc,h.inv_right,
    Matrix.one_mul,Matrix.mul_add,sub_add_eq_sub_sub]

theorem after_regular (h : Resolves C X S) (hr : regular C (X+Y)) :
    regular (advance C S) Y := by
  unfold regular at *
  rw [← factor h] at hr
  exact isUnit_of_mul_isUnit_right hr

theorem transfer_move {T W : Mid m K} (h : Resolves C X S) (ht : Resolves C (X+Y) T)
    (hw : Resolves (advance C S) Y W) (a : Left m K) (b : Right m K) :
    a*T*b = a*S*b + moveL C S a * W * moveR C S b := by
  rw [← ht.res_eq,(h.compose hw).res_eq]
  exact move_transfer _ _ _ _ _

theorem Vanishes.shift (h : Vanishes a C b s t)
    (hs : w ≤ s) (hx : Supported s x) (hr : Resolves C (scales x) S)
    (t' : Fin m → K) :
    Vanishes (moveL C S a) (advance C S) (moveR C S b) w t' := by
  apply vanishes_of_test
  intro L _ f y hy W hw
  have hx' := hx.map f
  have hy' := hy.mono hs
  have hr' := resolves_map hr f
  rw [scales_map] at hr'
  rw [advance_map] at hw
  have he := hr'.compose hw
  rw [← scales_add] at he
  have hz := h.test f _ (hx'.add hy') he
  rw [move_transfer,h.test f _ hx' hr',zero_add] at hz
  rw [moveL_map,moveR_map]
  exact hz

theorem Vanishes.extend_shift (h : Vanishes a C b s t)
    (hs : w ≤ s) (f : K →+* L) {x : Fin m → L} (hx : Supported s x)
    {S : Mid m L} (hr : Resolves (C.map f) (scales x) S) (t' : Fin m → L) :
    Vanishes (moveL (C.map f) S (a.map f)) (advance (C.map f) S)
      (moveR (C.map f) S (b.map f)) w t' := by
  have he : Vanishes (a.map f) (C.map f) (b.map f) s t' := by
    apply vanishes_of_test
    intro T _ g y hy W hw
    exact h.test (g.comp f) y hy hw
  exact he.shift hs hx hr t'

theorem vanishes_of_shift (hx : Supported s x) (hr : Resolves C (scales x) S)
    (hz : a*S*b = 0) (h : Vanishes (moveL C S a) (advance C S) (moveR C S b) s t) :
    Vanishes a C b s t := by
  apply vanishes_of_test
  intro L _ f y hy W hw
  have hr' := resolves_map hr f
  rw [scales_map] at hr'
  have hxy : Supported s (y - f ∘ x) := by
    intro i hi
    simp [hy i hi,hx i hi]
  have e : scales (f ∘ x) + scales (y - f ∘ x) = scales y := by
    rw [← scales_add,add_sub_cancel]
  rw [← e] at hw
  have hd := of_regular (after_regular hr' hw.regular)
  have hz' : a.map f * S.map f * b.map f = 0 := by
    rw [← Matrix.map_mul,← Matrix.map_mul,hz,Matrix.map_zero _ (map_zero f)]
  rw [transfer_move hr' hw hd,hz',zero_add,← moveL_map,← moveR_map]
  rw [← advance_map] at hd ⊢
  exact h.test f _ hxy hd

end Rank2.Internal
