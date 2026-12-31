import Rank2.Forest.Observe
import Rank2.Forest.Assemble

/-! The three products and the panel solve in a row space expansion use
different shapes. Their algorithms are part of a static configuration. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Space
open Matrix Elim Code Run

structure Builder (I J U : Type) where
  init : MM.Product U J I
  solve : Solve U J
  rows : (r : ℕ) → MM.Product (Fin r) J U
  finish : (r : ℕ) → MM.Product I J (Fin r)

variable {I J U K : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype J] [Fintype U]
    {A B : Wire} {g : Gauge K} {x : A K}
    {n w H s G h r : ℕ}
    {Y : Matrix I J K} {M : Matrix U J K} {P : Matrix J U K}
    {y : Bank A I J} {a : Bank A U J} {q : Fin r ↪ J}
    {p : Builder I J U}

structure Ready (p : Builder I J U) (n w H s G : ℕ) : Prop where
  rowsY : Fintype.card I ≤ n
  width : Fintype.card J ≤ n
  rowsM : Fintype.card U ≤ n
  fits : n ≤ w
  yi : Fintype.card I * Fintype.card J ≤ w
  ui : Fintype.card U * Fintype.card J ≤ w
  uy : Fintype.card U * Fintype.card I ≤ w
  uu : Fintype.card U * Fintype.card U ≤ w
  init : MM.Valid p.init w H
  solve : Gauss p.solve w s G
  rows : ∀ r, r ≤ Fintype.card U → MM.Valid (p.rows r) w H
  finish : ∀ r, r ≤ Fintype.card U → MM.Valid (p.finish r) w H

namespace Builder

def first (p : Builder I J U) (e : I → J) (y : Bank A I J) (a : Bank A U J) :=
  minusBank a (Code.call p.init (matrix fun u i => a u (e i)) (matrix y))

def firstH (n H h : ℕ) := h + prodH n H h h + 3

theorem first_expr (e : I → J) (hp : Ready p n w H s G)
    (hy : Delivers g y x Y 4 h) (ha : Delivers g a x M 4 h) :
    Expr g (first p e y a) x (clear e Y M) (30*w) (firstH n H h) := by
  have he := (ha.rows id e).product hy hp.init hp.rowsM hp.rowsY hp.width hp.fits hp.uy hp.yi
  exact (minusBank_expr ha he (hp.rowsM.trans hp.fits) hp.ui).weaken (by omega) le_rfl

def normalized (p : Builder I J U) (q : Fin r ↪ J)
    (c : Bank A J U) (a : Bank A U J) :=
  Code.call (p.rows r) (matrix fun i u => c (q i) u) (matrix a)

def normH (n H h : ℕ) := prodH n H (invH n h) h

theorem normalized_expr {c : Bank A J U} (hp : Ready p n w H s G)
    (ha : Delivers g a x M 4 h) (hc : Delivers g c x P 4 (invH n h))
    (hr : r ≤ Fintype.card U) :
    Expr g (normalized p q c a) x (panel q P M) (17*w) (normH n H h) := by
  have ht : Fintype.card (Fin r) ≤ Fintype.card U := by simpa using hr
  have hu := (Nat.mul_le_mul_right (Fintype.card U) ht).trans hp.uu
  exact ((hc.rows q id).product ha (hp.rows r hr) (ht.trans hp.rowsM) hp.rowsM
    hp.width hp.fits hu hp.ui).weaken (by omega) le_rfl

def finishCode (p : Builder I J U) (q : Fin r ↪ J) (y : Bank A I J)
    (l : Bank A (Fin r) J) :=
  let z := Code.call (p.finish r) (matrix fun i j => y i (q j)) (matrix l)
  Code.keep z (matrix (stackBank
    (Bank.sub (Bank.pull .fst y) (Code.get .snd)) (Bank.pull .fst l)))

def finishH (n H h b : ℕ) := h + prodH n H h b + 3

theorem finish_expr {b : ℕ} {D : Matrix (Fin r) J K} {l : Bank A (Fin r) J}
    (hp : Ready p n w H s G) (hy : Delivers g y x Y 4 h)
    (hl : Delivers g l x D 4 b) (hr : r ≤ Fintype.card U) :
    Expr g (finishCode p q y l) x (append Y q D) (43*w) (finishH n H h b) := by
  have ht : Fintype.card (Fin r) ≤ Fintype.card U := by simpa using hr
  have hu := (Nat.mul_le_mul_right (Fintype.card J) ht).trans hp.ui
  have hr' : Fintype.card I * Fintype.card (Fin r) ≤ w :=
    (Nat.mul_comm ..).le.trans ((Nat.mul_le_mul_right _ ht).trans hp.uy)
  have he := (hy.rows id q).product hl (hp.finish r hr) hp.rowsY (ht.trans hp.rowsM)
    hp.width hp.fits hr' hu
  have hA := (hy.before (B := Mat I J) _).sub (Delivers.saved he.2 x)
  have hB := (hl.before (B := Mat I J) (Y.submatrix id q * D)).weaken
    (by decide : 4 ≤ 4+(4+1)) (by unfold finishH prodH; omega : b ≤ finishH n H h b)
  have hr₁ : Fintype.card (I ⊕ Fin r) ≤ 2*w := by
    rw [Fintype.card_sum]
    have := hp.rowsY.trans hp.fits
    have := ht.trans (hp.rowsM.trans hp.fits)
    omega
  have hr₂ : Fintype.card (I ⊕ Fin r)*Fintype.card J ≤ 2*w := by
    rw [Fintype.card_sum,add_mul]
    have := hp.yi
    omega
  have hx := (hA.stack hB).materialize hr₁ hr₂
  exact ⟨(keep_meets he.1 hx.1).weaken (by omega)
    (by unfold finishH; omega),hx.2⟩

end Builder
end Rank2.Forest.Space
