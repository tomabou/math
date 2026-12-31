import Rank2.Prime.Weighted

/-! Constant-time expressions on two-by-two blocks, with a single static bound on cost and peak height. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

open Rank2.Internal.Cut (AddrV SelectV Track Mask)
open Rank2.Internal.Star (TableW)
open Frag
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {m d h w : ℕ}
    {A B : Wire} {x : A K} {W : Cells m K}

namespace Atomic
open scoped Classical

def roof (w h : ℕ) := w*(h+1)

theorem cost (hl : Low g h A x) {p : Code A B} {y : B K}
    (hc : cap p ≤ w) (he : val p x = y) :
    Cost g p x y w (roof w h) := by
  subst y
  exact (Cost.static p hl).weaken hc (Nat.mul_le_mul_right _ hc)

theorem test (hl : Low g h A x) {p : Code A Flag} {P : Prop}
    (hc : cap p ≤ w) (he : val p x = true ↔ P) :
    Tests g p x P w (roof w h) :=
  ⟨_,cost hl hc rfl,he⟩

def ne (i j : SelectV A m) := opposite ((.pair i j : Code A _).seq (Bridge.Scene.same m))

@[simp] theorem ne_iff (i j : SelectV A m) (x : A K) :
    val (ne i j) x = true ↔ val i x ≠ val j x := by
  rw [ne,val_opposite,val_seq,val_pair,Bridge.Scene.same_eq,decide_eq_true_eq]

def different (a b : Code A Scalar) := opposite (.isZero (.sub a b))

@[simp] theorem different_iff (a b : Code A Scalar) (x : A K) :
    val (different a b) x = true ↔ val a x ≠ val b x := by
  rw [different,val_opposite,val_isZero,val_sub,decide_eq_true_eq,sub_eq_zero]

def box (Y : Code A (TableW m)) (i j : SelectV A m) := (Y.read i).read j
def getH (Y : Code A (TableW m)) (i j : SelectV A m) := (box Y i j).get 1 0
def getP (Y : Code A (TableW m)) (i j : SelectV A m) := (box Y i j).get 0 0
def getQ (Y : Code A (TableW m)) (i j : SelectV A m) := (box Y i j).get 0 1
def getR (Y : Code A (TableW m)) (i j : SelectV A m) := (box Y i j).get 1 1
def getGap (Y : Code A (TableW m)) (i j : SelectV A m) := (getR Y i j).sub (getP Y j i)
def edge (Y : Code A (TableW m)) (i j : SelectV A m) := opposite (.isZero (getH Y i j))
def far (Y : Code A (TableW m)) (i j : SelectV A m) := both (ne i j) (.isZero (getH Y i j))

variable (Y : Code A (TableW m)) (i j k : SelectV A m) (x : A K)

@[simp] theorem getH_eq : val (getH Y i j) x = H (val Y x) (val i x) (val j x) := rfl
@[simp] theorem getP_eq : val (getP Y i j) x = P (val Y x) (val i x) (val j x) := rfl
@[simp] theorem getQ_eq : val (getQ Y i j) x = Q (val Y x) (val i x) (val j x) := rfl
@[simp] theorem getR_eq : val (getR Y i j) x = R (val Y x) (val i x) (val j x) := rfl
@[simp] theorem getGap_eq : val (getGap Y i j) x = gap (val Y x) (val i x) (val j x) := rfl

@[simp] theorem edge_iff : val (edge Y i j) x = true ↔ Edge (val Y x) (val i x) (val j x) := by
  rw [edge,val_opposite,val_isZero,getH_eq,decide_eq_true_eq]; rfl

@[simp] theorem far_iff : val (far Y i j) x = true ↔ Far (val Y x) (val i x) (val j x) := by
  rw [far,val_both,ne_iff,val_isZero,getH_eq,decide_eq_true_eq]; rfl


@[simp] theorem ne_flag (i j : SelectV A m) (x : A K) :
    val (ne i j) x = decide (val i x ≠ val j x) :=
  Bool.eq_iff_iff.mpr ((ne_iff ..).trans decide_eq_true_iff.symm)

@[simp] theorem edge_flag :
    val (edge Y i j) x = decide (Edge (val Y x) (val i x) (val j x)) :=
  Bool.eq_iff_iff.mpr ((edge_iff ..).trans decide_eq_true_iff.symm)

@[simp] theorem far_flag :
    val (far Y i j) x = decide (Far (val Y x) (val i x) (val j x)) :=
  Bool.eq_iff_iff.mpr ((far_iff ..).trans decide_eq_true_iff.symm)

@[simp] theorem both_flag (a b : Code A Flag) :
    val (both a b) x = (val a x && val b x) :=
  Bool.eq_iff_iff.mpr ((val_both ..).trans Bool.and_eq_true_iff.symm)

@[simp] theorem either_flag (a b : Code A Flag) :
    val (either a b) x = (val a x || val b x) :=
  Bool.eq_iff_iff.mpr ((val_either ..).trans Bool.or_eq_true_iff.symm)

@[simp] theorem opposite_flag (a : Code A Flag) :
    val (opposite a) x = !(val a x) := by
  apply Bool.eq_iff_iff.mpr
  rw [val_opposite]
  simp

def angleF := ((getH Y i k).mul (getGap Y j i)).add ((getH Y j k).mul (getGap Y i j))

def firstF :=
  ((getH Y i k).mul ((getP Y k j).sub (getP Y i j))).add
    ((getH Y k j).mul ((getR Y i k).sub (getR Y i j)))

@[simp] theorem angle_eq :
    val (angleF Y i j k) x = angle (val Y x) (val i x) (val j x) (val k x) := rfl

@[simp] theorem first_eq :
    val (firstF Y i j k) x = first (val Y x) (val i x) (val j x) (val k x) := rfl

def bad (r : Rule) :=
  let a := opposite (.isZero (angleF Y i j k))
  let f := opposite (.isZero (firstF Y i j k))
  both (far Y i j) (both (edge Y i k) (both (edge Y j k)
    (match r with | .full => a | .unit => f | .half => either a f)))

@[simp] theorem bad_iff (r : Rule) :
    val (bad Y i j k r) x = true ↔ r.Bad (val Y x) (val i x) (val j x) (val k x) := by
  cases r <;> rw [bad,val_both,far_iff,val_both,edge_iff,val_both,edge_iff] <;>
    dsimp only [Rule.Bad]
  · rw [val_opposite,val_isZero,angle_eq,decide_eq_true_eq]
  · rw [val_opposite,val_isZero,first_eq,decide_eq_true_eq]
  rw [val_either,val_opposite,val_opposite,val_isZero,val_isZero,angle_eq,first_eq,
    decide_eq_true_eq,decide_eq_true_eq]

theorem bad_test (hl : Low g h (TableW m) W) (r : Rule) (i j k : Fin m) :
    Tests g (bad .arg (.addr i) (.addr j) (.addr k) r) W (r.Bad W i j k) 1024
      (roof 1024 h) := by
  apply test hl
  · cases r <;> simp only [ne,bad,both,either,opposite,far,edge,angleF,firstF,getGap,getP,getH,getR,box,Bridge.Scene.same,Code.get,Code.atIdx,Code.add,Code.mul,Code.sub,cap] <;> decide
  exact bad_iff .. 

end Atomic

end Rank2.Prime
