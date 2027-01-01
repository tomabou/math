import WLMI.ThreadBits.TransferWide
import WLMI.ThreadBits.StartFee

/-! # Dimension-only polynomial upper bounds for the complete transfer coefficients -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace WLMI.ThreadBits
open History Height Height.Flow LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (Joint tree world)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u J j k g D m i s d e q : ℕ}
    {O : Origin K l r} {P Q : Policy}

namespace Transfer
open ProductBits
variable {F : MM.Family a a a (a+a+d)}

def ceiling (i : ℕ) := inputBudget i i i i (578*i) i
def dim (i : ℕ) := 578*i
def unitPrice (F : MM.Family a a a (a+a+d)) (s b i : ℕ) :=
  b + (s+1)*Fixed.rate F.rule*(Fixed.size F.rule+i+1)
def inversePrice (F : MM.Family a a a (a+a+d)) (s b i : ℕ) :=
  let g := fun r u => r*(u+i+r)
  let h := 2*s
  let z := g h b
  unitPrice F h (3*(z+g (h+h) z+h+i+1)) i

def densePrice (F : MM.Family a a a (a+a+d)) (i : ℕ) :=
  let b := ceiling i + i + i + 1
  max i (max (inversePrice F (dim i) b i) (unitPrice F (dim i) b i))

def shifted (b j i : ℕ) := b + (j+j+i+1) + i
def board (i : ℕ) :=
  let r := dim i
  let z := r+r
  let b := ceiling i
  let u := b+0+i
  let v := shifted b i i+0+i
  let c := v+u+i+r+1
  max b (u+z*(c+i+z)+i+z)
def replyHeight (i : ℕ) :=
  let r := dim i
  let b := board i
  b+b+i+r+(r*(b+i+r))
def duoPrice (F : MM.Family a a a (a+a+d)) (b c i : ℕ) :=
  let r := dim i
  max (unitPrice F (r+r) b i) (inversePrice F (r+r) (c+b+i+r+1) i)
def sendPrice (F : MM.Family a a a (a+a+d)) (i : ℕ) :=
  max (ceiling i) (duoPrice F (ceiling i) (shifted (ceiling i) i i) i)
def queryPrice (F : MM.Family a a a (a+a+d)) (i : ℕ) :=
  let r := dim i
  max (max (board i) (inversePrice F (r+r) (board i) i)) (unitPrice F (r+r) (board i) i)
def buildPrice (F : MM.Family a a a (a+a+d)) (i : ℕ) :=
  let b := ceiling i
  max b (duoPrice F (b+0+i) (shifted b i i+0+i) i)
def finishPrice (F : MM.Family a a a (a+a+d)) (i : ℕ) :=
  let b := replyHeight i
  max b (duoPrice F (b+(b+1)+i) (shifted b (i+i+i) i + 0 + i) i)
def widePrice (F : MM.Family a a a (a+a+d)) (i : ℕ) :=
  max (max i (max (sendPrice F i) (1+buildPrice F i+queryPrice F i))) (finishPrice F i)


theorem ceiling_poly : Poly ceiling := by
  unfold ceiling inputBudget inputPanel
  poly_bound

theorem dim_poly : Poly dim := by
  unfold dim
  poly_bound

theorem unit_poly (F : MM.Family a a a (a+a+d)) {f g : ℕ → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun i => unitPrice F (f i) (g i) i) := by
  unfold unitPrice
  exact hg.add ((((hf.add (Poly.const _)).mul (Poly.const _))).mul
    (((Poly.const _).add Poly.id).add (Poly.const _)))

theorem inverse_poly (F : MM.Family a a a (a+a+d)) {f g : ℕ → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun i => inversePrice F (f i) (g i) i) := by
  have h := (Poly.const 2).mul hf
  have z := h.mul ((hg.add Poly.id).add h)
  have z' := (h.add h).mul ((z.add Poly.id).add (h.add h))
  exact unit_poly F h ((Poly.const 3).mul ((((z.add z').add h).add Poly.id).add (Poly.const 1)))

theorem shifted_poly {f g : ℕ → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun i => shifted (f i) (g i) i) :=
  (hf.add (((hg.add hg).add Poly.id).add (Poly.const 1))).add Poly.id

theorem duo_poly (F : MM.Family a a a (a+a+d)) {f g : ℕ → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun i => duoPrice F (f i) (g i) i) :=
  (unit_poly F (dim_poly.add dim_poly) hf).sup
    (inverse_poly F (dim_poly.add dim_poly) ((((hg.add hf).add Poly.id).add dim_poly).add (Poly.const 1)))

theorem board_poly : Poly board := by
  unfold board
  dsimp only
  repeat' first | exact ceiling_poly | exact dim_poly | exact Poly.id | apply shifted_poly | apply Poly.const | apply Poly.add | apply Poly.mul | apply Poly.sup

theorem reply_poly : Poly replyHeight := by
  unfold replyHeight
  dsimp only
  repeat' first | exact board_poly | exact dim_poly | exact Poly.id | apply Poly.const | apply Poly.add | apply Poly.mul


theorem dense_poly (F : MM.Family a a a (a+a+d)) : Poly (densePrice F) := by
  have h := ((ceiling_poly.add Poly.id).add Poly.id).add (Poly.const 1)
  exact Poly.id.sup ((inverse_poly F dim_poly h).sup (unit_poly F dim_poly h))

theorem wide_poly (F : MM.Family a a a (a+a+d)) : Poly (widePrice F) := by
  have hs : Poly (sendPrice F) :=
    ceiling_poly.sup (duo_poly F ceiling_poly (shifted_poly ceiling_poly Poly.id))
  have hb : Poly (buildPrice F) := ceiling_poly.sup
    (duo_poly F ((ceiling_poly.add (Poly.const 0)).add Poly.id)
      (((shifted_poly ceiling_poly Poly.id).add (Poly.const 0)).add Poly.id))
  have hq : Poly (queryPrice F) :=
    (board_poly.sup (inverse_poly F (dim_poly.add dim_poly) board_poly)).sup
      (unit_poly F (dim_poly.add dim_poly) board_poly)
  have hz : Poly (finishPrice F) := reply_poly.sup
    (duo_poly F ((reply_poly.add (reply_poly.add (Poly.const 1))).add Poly.id)
      (((shifted_poly reply_poly ((Poly.id.add Poly.id).add Poly.id)).add (Poly.const 0)).add Poly.id))
  exact (Poly.id.sup (hs.sup (((Poly.const 1).add hb).add hq))).sup hz

end Transfer
end WLMI.ThreadBits
