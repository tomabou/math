import Rank2.Internal.Price
import Rank2.MatrixCode

/-! Matrix multiplication with a pluggable proved bilinear program,
together with the surrounding array operations. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cost
open Code Run

variable {A B D E : Wire} {I J U K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {w w' h h' t H N : ℕ}
    {x : A K} {y : B K} {z : D K} {a : E K}

theorem call {p : Code A B} {q : Code A D} {r : Code (Both B D) E}
    (hp : Cost g p x y w h) (hq : Cost g q x z w' h') (hr : Cost g r (y,z) a t H) :
    Cost g (Code.call r p q) x a (w+w'+t) (max (max h h') H) :=
  (hp.pair hq).seq hr

variable [Fintype I] [Fintype J] [Fintype U]
    {M : Matrix I J K} {p : Code A (Mat I J)}

theorem cell (hp : Cost g p x M w h) (i : I) (j : J) :
    Cost g (.get p i j) x (M i j) (w+4) h :=
  (hp.get i).get j

omit [Fintype I] [Fintype J] in
theorem expr (hp : Cost g p x M w h) : Expr g p x M w h := ⟨hp.run,hp.low⟩

theorem matMul {C : Matrix J U K} {q : Code A (Mat J U)} {f : MM.Product I U J}
    (hp : Cost g p x M w h) (hq : Cost g q x C w' h') (hf : MM.Valid f t H)
    (hi : Fintype.card I ≤ N) (hj : Fintype.card J ≤ N) (hu : Fintype.card U ≤ N) :
    Cost g (Code.call f p q) x (M*C) (w+w'+t) (prodH N H h h') := by
  have he := hp.expr.mul hq.expr hf hi hj hu
  exact ⟨he.1,he.2⟩

def plusM : Code (Both (Mat I J) (Mat I J)) (Mat I J) :=
  .matrix fun i j => .add (.get .fst i j) (.get .snd i j)

def plusW (I J : Type) [Fintype I] [Fintype J] := Code.matCost (Fintype.card I) (Fintype.card J) 9

theorem matAdd {C : Matrix I J K} {q : Code A (Mat I J)}
    (hp : Cost g p x M w h) (hq : Cost g q x C w' h') :
    Cost g (Code.call plusM p q) x (M+C) (w+w'+plusW I J) (h+h'+3) := by
  have hl := Cost.fst (D := Mat I J) hp.low C
  have hr := Cost.snd (A := Mat I J) M hq.low
  have ho : Cost g (plusM (I := I) (J := J)) (M,C) (M+C) (plusW I J) (h+h'+3) :=
    Cost.matrix (fun i j => (hl.cell i j).add (hr.cell i j))
  exact (hp.call hq ho).weaken le_rfl (by omega)

theorem matSub {C : Matrix I J K} {q : Code A (Mat I J)}
    (hp : Cost g p x M w h) (hq : Cost g q x C w' h') :
    Cost g (Code.call Code.minusM p q) x (M-C) (w+w'+plusW I J) (h+h'+3) := by
  have hl := Cost.fst (D := Mat I J) hp.low C
  have hr := Cost.snd (A := Mat I J) M hq.low
  have ho : Cost g (Code.minusM (I := I) (J := J)) (M,C) (M-C) (plusW I J) (h+h'+3) :=
    Cost.matrix (fun i j => (hl.cell i j).sub (hr.cell i j))
  exact (hp.call hq ho).weaken le_rfl (by omega)

end Rank2.Internal.Cost
