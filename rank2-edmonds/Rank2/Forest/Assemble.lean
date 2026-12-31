import Rank2.Forest.Bank

/-! Rectangular array rules for the fast space update and table cache.
The parameter L bounds each *area*, not the square of the longest side. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run

variable {I J T K : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype J] [Fintype T]
    {A B : Wire} {x : A K} {y : B K} {g : Gauge K}
    {n w u v h b L H : ℕ}
    {M N : Matrix I J K} {a c : Bank A I J} {d : Bank A J T} {D : Matrix J T K}
    {p : Code A (Mat I J)} {m : MM.Product I T J}

theorem area_bound {i j w : ℕ} (hi : i ≤ L) (hij : i*j ≤ L) :
    matCost i j w ≤ (w+4)*L := by
  unfold matCost
  rw [mul_add,← mul_assoc]
  have hh := Nat.add_le_add (Nat.mul_le_mul_right (w+2) hij) (Nat.mul_le_mul_right 2 hi)
  exact hh.trans_eq (by ring)

theorem Delivers.materialize (ha : Delivers g a x M w h)
    (hi : Fintype.card I ≤ L) (hij : Fintype.card I * Fintype.card J ≤ L) :
    Expr g (matrix a) x M ((w+4)*L) h :=
  ⟨ha.pack.weaken (area_bound hi hij) le_rfl,ha.small⟩

theorem Delivers.product (ha : Delivers g a x M w h) (hd : Delivers g d x D u b)
    (hm : MM.Valid m v H) (hi : Fintype.card I ≤ n) (hj : Fintype.card J ≤ n)
    (ht : Fintype.card T ≤ n) (hn : n ≤ L) (hij : Fintype.card I * Fintype.card J ≤ L)
    (hjt : Fintype.card J * Fintype.card T ≤ L) :
    Expr g (Code.call m (matrix a) (matrix d)) x (M*D)
      ((w+u+8)*L+v) (prodH n H h b) :=
  ((ha.materialize (hi.trans hn) hij).mul
    (hd.materialize (hj.trans hn) hjt) hm hi hj ht).weaken (by ring_nf; omega) le_rfl

theorem bank_shift {a : Bank A I J} (ha : Delivers g a x M w h) (y : B K) :
    Delivers g (Bank.pull .fst a) (x,y) M w h := ha.before y

def minusBank (a : Bank A I J) (p : Code A (Mat I J)) :=
  Code.keep p (matrix (Bank.sub (Bank.pull .fst a) (Code.get .snd)))

theorem minusBank_expr (ha : Delivers g a x M w h) (hp : Expr g p x N v b)
    (hi : Fintype.card I ≤ L) (hij : Fintype.card I * Fintype.card J ≤ L) :
    Expr g (minusBank a p) x (M-N) (v+(w+9)*L) (h+b+3) := by
  have he := ((ha.before (B := Mat I J) N).sub (Delivers.saved hp.2 x)).materialize hi hij
  exact ⟨(keep_meets hp.1 he.1).weaken (by ring_nf; omega) (by omega),he.2⟩

def plusBank (a : Bank A I J) (p : Code A (Mat I J)) :=
  Code.keep p (matrix (Bank.add (Bank.pull .fst a) (Code.get .snd)))

theorem plusBank_expr (ha : Delivers g a x M w h) (hp : Expr g p x N v b)
    (hi : Fintype.card I ≤ L) (hij : Fintype.card I * Fintype.card J ≤ L) :
    Expr g (plusBank a p) x (M+N) (v+(w+9)*L) (h+b+3) := by
  have he := ((ha.before (B := Mat I J) N).add (Delivers.saved hp.2 x)).materialize hi hij
  exact ⟨(keep_meets hp.1 he.1).weaken (by ring_nf; omega) (by omega),he.2⟩

def stackBank (a : Bank A I J) (d : Bank A T J) : Bank A (I ⊕ T) J :=
  Sum.elim a d

theorem Delivers.stack {d : Bank A T J} {D : Matrix T J K}
    (ha : Delivers g a x M w h) (hd : Delivers g d x D w h) :
    Delivers g (stackBank a d) x (Matrix.fromRows M D) w h := by
  rintro (i|i) j
  · exact ha i j
  · exact hd i j

theorem Delivers.expr (hp : Expr g p x M w h) :
    Delivers g (Code.get p) x M (w+4) h :=
  Delivers.read hp.1 hp.2

end Rank2.Forest
