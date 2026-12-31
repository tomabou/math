import Rank2.Prime.Travel

/-! Constant-size first-, second- and mixed-coefficient expressions used by the obstruction searches. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

open Rank2.Internal.Cut (AddrV SelectV Track Mask PrimeReply)
open Rank2.Internal.Star (TableW)
open Frag
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {m d h w n l N L : ℕ}
    {A B D : Wire} {x : A K} {y : B K} {W Z : Cells m K}
    {z : Fin d → K} {s : Support m} {o i j k : Fin m}
variable {T : Tariff m} {U V : Prop} {p q : Code A (PrimeReply m)} {r : PrimeReply m K}
variable {E : Supply d m} {need : Bool}
open Atomic

namespace Atomic

variable (Y : Code A (TableW m)) (i j k l : SelectV A m) (x : A K)

def detF := ((getP Y i j).mul (getR Y i j)).sub ((getQ Y i j).mul (getH Y i j))
def pathF :=
  ((((getH Y i j).mul (getP Y j k)).add ((getR Y i j).mul (getH Y j k))).mul
    (getP Y k l)).add
    ((((getH Y i j).mul (getQ Y j k)).add ((getR Y i j).mul (getR Y j k))).mul
      (getH Y k l))
def linearF :=
  (((getH Y i j).mul ((getP Y i k).add (getP Y j k))).sub
    ((getH Y i k).mul ((getP Y i j).sub (getP Y k j)))).add
      ((getH Y j k).mul ((getR Y i j).sub (getR Y i k)))
def quadF := ((pathF Y k i j k).add ((getH Y i k).mul (detF Y j k))).sub
  ((getH Y j k).mul (detF Y i k))

def sumF := (getP Y j i).add (getR Y i j)
def prodF := (getP Y j i).mul (getR Y i j)
def triF := Code.pair ((linearF Y i j k).sub ((getH Y i j).mul (sumF Y k l)))
    ((quadF Y i j k).sub ((getH Y i j).mul (prodF Y k l)))
def pairF := Code.pair ((sumF Y k i).sub (sumF Y k j)) ((prodF Y k i).sub (prodF Y k j))
def exposeF := Code.pair (linearF Y i j k) (quadF Y i j k)

def sigmaF := ((getR Y i j).sub (getR Y i k)).divide (getH Y i k)
def thirdF :=
  (((getQ Y i j).sub (getQ Y k j)).sub (getQ Y i k)).sub
    ((sigmaF Y i j k).mul ((getP Y i k).sub (getR Y k j)))
def fourthF :=
  ((((getQ Y i j).sub (getQ Y i l)).sub (getQ Y k j)).add (getQ Y k l)).add
    ((sigmaF Y i j k).mul ((getR Y k j).sub (getR Y k l)))

@[simp] theorem detF_eq :
    val (detF Y i j) x = (show Mat2 K from val Y x (val i x) (val j x)).det := (det_eq ..).symm
@[simp] theorem pathF_eq :
    val (pathF Y i j k l) x = path (val Y x) (val i x) (val j x) (val k x) (val l x) :=
  (path_eq ..).symm
@[simp] theorem linearF_eq :
    val (linearF Y i j k) x = Pulse.linear (val Y x) (val i x) (val j x) (val k x) := rfl
@[simp] theorem quadF_eq :
    val (quadF Y i j k) x = Pulse.quad (val Y x) (val i x) (val j x) (val k x) := by
  rw [quadF,val_sub,val_add,val_mul,val_mul,detF_eq,detF_eq,pathF_eq];rfl
@[simp] theorem triF_eq :
    val (triF Y i j k l) x =
      (Numeric.linearTri (val Y x) (val i x) (val j x) (val k x) (val l x),
       Numeric.quadTri (val Y x) (val i x) (val j x) (val k x) (val l x)) := by
  rw [triF,val_pair,val_sub,val_sub,quadF_eq];rfl
@[simp] theorem pairF_eq :
    val (pairF Y i j k) x =
      (Numeric.linearPair (val Y x) (val k x) (val i x) (val j x),
       Numeric.quadPair (val Y x) (val k x) (val i x) (val j x)) := rfl
@[simp] theorem exposeF_eq :
    val (exposeF Y i j k) x =
      (Pulse.linear (val Y x) (val i x) (val j x) (val k x),
       Pulse.quad (val Y x) (val i x) (val j x) (val k x)) := by
  rw [exposeF,val_pair,quadF_eq];rfl
@[simp] theorem sigmaF_eq :
    val (sigmaF Y i j k) x = sigma (val Y x) (val i x) (val j x) (val k x) := by
  rw [sigmaF,val_divide];rfl
@[simp] theorem thirdF_eq :
    val (thirdF Y i j k) x = third (val Y x) (val i x) (val j x) (val k x) := by
  rw [thirdF,val_sub,val_mul,sigmaF_eq];rfl
@[simp] theorem fourthF_eq :
    val (fourthF Y i j k l) x = fourth (val Y x) (val i x) (val j x) (val k x) (val l x) := by
  rw [fourthF,val_add,val_mul,sigmaF_eq];rfl

def fail (p : Code A (Both Scalar Scalar)) :=
  either (opposite (.isZero (.seq p .fst))) (opposite (.isZero (.seq p .snd)))

theorem fail_iff (p : Code A (Both Scalar Scalar)) :
    val (fail p) x = true ↔ ¬((val p x).1 = 0 ∧ (val p x).2 = 0) := by
  rw [fail,val_either,val_opposite,val_opposite,val_isZero,val_isZero,val_seq,val_seq,
    val_fst,val_snd,decide_eq_true_eq,decide_eq_true_eq]
  tauto

theorem fail_tri :
    val (fail (triF Y i j k l)) x = true ↔
      ¬Pulse.Id (val Y x) (val i x) (val j x) (val k x) (val l x) := by
  rw [fail_iff,triF_eq]
  simp only [Numeric.linearTri,Numeric.quadTri,sub_eq_zero]
  exact not_congr ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.fst,h.snd⟩⟩

theorem fail_pair :
    val (fail (pairF Y i j k)) x = true ↔
      ¬Numeric.atPair (val Y x) (val k x) (val i x) (val j x) := by
  rw [fail_iff,pairF_eq]
  simp only [Numeric.linearPair,Numeric.quadPair,sub_eq_zero]
  rfl

end Atomic

end Rank2.Prime
