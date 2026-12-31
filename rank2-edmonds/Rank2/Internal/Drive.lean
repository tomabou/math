import Rank2.Internal.Hub

/-! The original drive is either the fixed unit (after feedback), or a
nonzero multiple determined by a vanishing actual output (before feedback). -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star
open Cut Transfer Pencil

variable {m : ℕ} {K : Type} [Field K] {i j k : Fin m} {W : Cells m K}
    {D F G : Frames m K} {h x y : Fin m → K} {z : Col K} {p c : K} {A S C R : Mid m K}
    {u v : State m K} {a r : Left m K} {b e w : Right m K}

theorem all_on (w : Right m K) : On (Support.all m) w :=
  fun _ hi => False.elim (Bool.noConfusion hi)

theorem driven (hf : Framed a b (Support.all m) F G)
    (hu : w = scales x * (c • b + C * w)) : Driven (cells F C G) (state G w) x c := by
  intro i
  conv_lhs => rw [state,hu,col_scale]
  rw [show col (c • b + C * w) i = c • col b i + col (C * w) i from rfl,col_sum]
  simp only [Matrix.mul_smul,Matrix.mul_add,frame_src hf,Matrix.mul_sum,
    cells,Matrix.mul_assoc,hf.to_state (all_on w)]

theorem eq_solve (hr : Resolves C (scales x) R) (b : Right m K) :
    R*b = scales x * (b + C*(R*b)) := by
  rw [Matrix.mul_add,← Matrix.mul_assoc _ C,← Matrix.mul_assoc _ R,← Matrix.add_mul,hr.left]

theorem unit_drive (hf : Framed a b (Support.all m) F G) (hr : Resolves C (scales x) R) :
    Driven (cells F C G) (state G (R*b)) x 1 :=
  driven hf (by rw [one_smul]; exact eq_solve hr b)

theorem adjust (hf : Framed a b (Support.all m) F G) (hr : Resolves C (scales x) R)
    (hz : a*R*b = 0) (r : Left m K) (e : Right m K) :
    Driven (cells F (closed a C b r e) G) (state G (R*b)) x (1+(r*(R*b)) () ()) := by
  have he : b * (r*(R*b)) = (r*(R*b)) () () • b := by
    ext i j; cases j; simp [Matrix.mul_apply,mul_comm]
  rw [Matrix.mul_assoc] at hz
  apply driven hf
  rw [closed,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_assoc b,Matrix.mul_assoc e,
    hz,Matrix.mul_zero,sub_zero,he,add_smul,one_smul,add_assoc,add_sub_cancel]
  exact eq_solve hr b

theorem scalar_output (hf : Framed a b (Support.all m) F G)
    (hw : Spokes (cells F C G) k D h A p) (hr : Resolves C (scales x) R)
    (hs : Resolves A (scales (amp x h)) S) (hp : 1-x k*p ≠ 0) :
    (a*R*b) () () = skew (block (advance A S) k k) (ratio (x k) p) := by
  rw [Matrix.mul_assoc,hf.scalar_output (all_on _),hw.total (unit_drive hf hr) hs hp,one_mul]

theorem lift_point (hf : Framed a b (Support.all m) F G)
    (hw : Spokes (cells F (closed a C b r e) G) k D h A p) (hr : Resolves C (scales x) R)
    (hs : Resolves A (scales (amp x h)) S) (hp : 1-x k*p ≠ 0)
    (hn : skew (block (advance A S) k k) (ratio (x k) p) ≠ 0) :
    a*R*b ≠ 0 := by
  intro hz
  have hu := adjust hf hr hz r e
  have hx := hw.total hu hs hp
  rw [← hf.scalar_output (all_on _),← Matrix.mul_assoc,hz,Matrix.zero_apply] at hx
  have hc := (mul_eq_zero.mp hx.symm).resolve_right hn
  rw [hc] at hu
  have hv := hw.null hu hs hp
  have ht : R*b = 0 := by
    ext ⟨i,l⟩ j
    have hm := hf.to_state (all_on (R*b)) i
    rw [hv,Pi.zero_apply,Matrix.mul_zero] at hm
    exact congrFun (congrFun hm.symm l) j
  rw [ht,Matrix.mul_zero,Matrix.zero_apply,add_zero] at hc
  exact one_ne_zero hc

def adjustC (a : Left m K) (C : Mid m K) (b : Right m K) (F G : Frames m K)
    (W : Cells m K) (k : Fin m) :=
  closed a C b (loadRow G (f W k)) (loadCol F (g W k))

theorem Center.realize (hw : Center W k) (hf : Framed a b (Support.all m) F G)
    (he : W = cells F C G) :
    Spokes (cells F (adjustC a C b F G W k) G) k (fan W k)
      (weight W k) (expand (table W k)) (W k k 0 0) := by
  have ht : cells F (adjustC a C b F G W k) G = tuned W k := by
    funext i j
    rw [adjustC,cells_closed hf,← he]; rfl
  rw [ht]; exact hw.spokes

end Rank2.Internal.Star
