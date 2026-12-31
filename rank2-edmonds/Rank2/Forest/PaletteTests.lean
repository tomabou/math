import Rank2.Forest.PaletteScales

/-! Factor each forbidden wedge into three binary relations. Only
the common-neighbor labels are restricted to a finite list. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Internal Frag Scan
open Internal.Cut (SelectV PrimeReply)
open Internal.Star (TableW)
variable {m d h : ℕ} {K : Type} [Field K] {W : Cells m K}
    {i j k l o : Fin m} {p q : Fin m → Fin m} {r : Fin m → K} {c : K}
    {half : Bool} {g : Gauge K} {z : Fin d → K} {T : Tariff m} {E : Supply d m}

namespace PaletteBits
open Atomic

variable [DecidableEq K]

def signedF (a : Mark) (X : Code (Source d m) Scalar) :=
  Code.cond (.flag a.1) X (.sub (.lit false) X)

def bitF (a : Mark) (X : Code (Source d m) Scalar) :=
  Code.cond (.flag a.2) X (.lit false)

theorem signed_eq (a : Mark) (X : Code (Source d m) Scalar) (x : Source d m K) :
    val (signedF a X) x = signed a (val X x) := by
  rw [signedF,val_cond,val_flag,val_sub,val_false,zero_sub,signed]

theorem bit_eq (a : Mark) (X : Code (Source d m) Scalar) (x : Source d m K) :
    val (bitF a X) x = bit a (val X x) := by
  rw [bitF,val_cond,val_flag,val_false,bit]

def labelF (half : Bool) (o : Fin m) (a : Mark) (i k : Fin m) : Code (Source d m) Flag :=
  let Y := Scan.row d m
  let r := rootF (d := d) half
  both (edge Y (.addr i) (.addr k))
    (both (equal ((getH Y (.addr i) (.addr k)).mul (scaleF half o)) ((signedF a (r i)).mul (r k)))
      (equal (getP Y (.addr k) (.addr i)) (bitF a (r i))))

theorem label_ok (hu : Mode half W p q) (hr : Ready g h z W) (o : Fin m) (a : Mark) (i k : Fin m) :
    Tests g (labelF half o a i k) ((z,W),p,q)
      (Label W (roots half W p q) (scale half W p q o) a i k) allowance (roof allowance h) := by
  apply Atomic.test (refs_low hr p q)
  · cases half <;> simp only [labelF,signedF,bitF,rootF,scaleF,chosen,equal,Scan.row,non,nbr,
      Bool.false_eq_true,ite_false,ite_true,edge,opposite,both,getGap,getP,getR,getH,box,
      Code.get,Code.atIdx,Code.divide,Code.mul,Code.sub,cap] <;> decide
  rw [labelF,val_both,edge_iff,val_both,equal_iff,val_mul,scale_eq,val_mul,signed_eq,root_eq hu,
    root_eq hu,equal_iff,bit_eq,root_eq hu]
  exact Iff.rfl

def sumF (half : Bool) (a : Pair) (i j : Fin m) : Code (Source d m) Scalar :=
  let Y := Scan.row d m
  let r := rootF (d := d) half
  ((signedF a.1 (r i)).mul (getGap Y (.addr j) (.addr i))).add
    ((signedF a.2 (r j)).mul (getGap Y (.addr i) (.addr j)))

def diffF (half : Bool) (a : Pair) (i j : Fin m) : Code (Source d m) Scalar :=
  let Y := Scan.row d m
  let r := rootF (d := d) half
  ((signedF a.1 (r i)).mul ((bitF a.2 (r j)).sub (getP Y (.addr i) (.addr j)))).sub
    ((signedF a.2 (r j)).mul ((bitF a.1 (r i)).sub (getR Y (.addr i) (.addr j))))

def violationF (half : Bool) (a : Pair) (i j : Fin m) : Code (Source d m) Flag :=
  both (far (Scan.row d m) (.addr i) (.addr j))
    (opposite (both (.isZero (sumF half a i j)) (.isZero (diffF half a i j))))

theorem violation_ok (hu : Mode half W p q) (hr : Ready g h z W) (a : Pair) (i j : Fin m) :
    Tests g (violationF half a i j) ((z,W),p,q)
      (Violation W (roots half W p q) a i j) allowance (roof allowance h) := by
  apply Atomic.test (refs_low hr p q)
  · cases half <;> simp only [violationF,sumF,diffF,signedF,bitF,rootF,chosen,Scan.row,non,nbr,
      Bool.false_eq_true,ite_false,ite_true,far,ne,Bridge.Scene.same,opposite,both,getGap,getP,getR,getH,box,
      Code.get,Code.atIdx,Code.divide,Code.mul,Code.add,Code.sub,cap] <;> decide
  rw [violationF,val_both,far_iff,val_opposite,val_both,val_isZero,val_isZero,
    decide_eq_true_eq,decide_eq_true_eq]
  simp only [sumF,diffF,val_add,val_sub,val_mul,signed_eq,bit_eq,root_eq hu]
  exact Iff.rfl

def scout (half : Bool) (E : Supply d m) (a : Pair) : Code (Source d m) (BoolMM.Result m) :=
  Star.Scout.seek E.o E.lib (labelF half E.o a.1) (fun k j => labelF half E.o a.2 j k)
    (violationF half a)

theorem scout_ok (ha : Available E T false) (hu : Mode half W p q) (hr : Ready g h z W) (a : Pair) :
    Executes T g h 1 (scout half E a) ((z,W),p,q)
      (BoolMM.Found (Bad W (roots half W p q) (scale half W p q E.o) a)) := by
  apply ha.seek (X := Label W (roots half W p q) (scale half W p q E.o) a.1)
    (Y := fun k j => Label W (roots half W p q) (scale half W p q E.o) a.2 j k)
    (Z := Violation W (roots half W p q) a)
    (label_ok hu hr E.o _) (fun k j => label_ok hu hr E.o _ j k) (violation_ok hu hr a)
    (fun _ _ _ => Iff.rfl)

def runOne (half : Bool) (E : Supply d m) (a : Pair) : TestRefs d m :=
  dispatch E.o (scout half E a) (fun _ _ _ => stop E.o) (pass E.o)

theorem runOne_ok (ha : Available E T false) (hu : Mode half W p q) (hr : Ready g h z W)
    (hw : Standard W) (hg : Naji.Prime (Edge W)) (hb : ¬Balanced W)
    (hs : Sure W (roots half W p q) (scale half W p q E.o)) (a : Pair) :
    Executes T g h 6 (runOne half E a) ((z,W),p,q)
      (Check W 6 (∀ i k j, ¬Bad W (roots half W p q) (scale half W p q E.o) a i k j)) := by
  apply dispatch_ok (n := 1) E.o (refs_low hr p q) (scout_ok ha hu hr a)
  · intro i k j he
    exact decline _ (fun hm => necessary hw hg hb hs hm a i k j he)
  intro hn
  exact accept _ hn

end PaletteBits
end Rank2.Prime

