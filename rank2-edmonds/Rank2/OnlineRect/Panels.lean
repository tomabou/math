import Rank2.OnlineRect.Service
import Rank2.Meso.Panels

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineRect
open Online Online.Ordinal
open Forest.Stripe Meso.Delay
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable {q : Kernel} {g : ℕ → ℕ} {s : ℕ} [Fintype I] [Fintype J] [Fintype T]
    [Address I] [Address J]

private theorem pack {i j t x y z e : ℕ} (h : Budget i j t e)
    (hi : x ≤ i) (hj : y ≤ j) (ht : z ≤ t) :
    Budget x y z e :=
  ⟨h.pos,hi.trans h.large,hj.trans h.middle,ht.trans h.narrow,
    (Nat.mul_le_mul hi hj).trans h.outer,(Nat.mul_le_mul hi ht).trans h.left,
    (Nat.mul_le_mul ht hj).trans h.right⟩

theorem edge_le (d H : ℕ) (hs : s ≤ reach m) : H+steps d s ≤ edge m H := by
  unfold edge steps
  have := Nat.div_le_self s d
  omega

theorem Outer.ratedRows [Address T] (h : Outer q (reach m) (8*b) (8*d) w H)
    (hs : s ≤ reach m) (hi : Fintype.card I ≤ steps d s * (8*d))
    (hj : Fintype.card J ≤ reach m) (ht : Fintype.card T ≤ 8*b)
    (hu : Fintype.card I ≤ reach m) (hw : Fintype.card T ≤ reach m)
    (hg : g (Fintype.card I) = steps d s) :
    Rated (q.rows g I J T) (reach m) (77*steps d s*w) (steps d s*w) (edge m H) :=
  ⟨(h.rows (unitSteps ..) hi hj ht hg).weaken le_rfl (edge_le d H hs),hu,hj,hw,
   pack (h.cost.inflate (unitSteps ..)).roll hi hj ht⟩

theorem Outer.ratedCols [Address T] (h : Outer q (reach m) (8*b) (8*d) w H)
    (hs : s ≤ reach m) (hi : Fintype.card I ≤ reach m)
    (hj : Fintype.card J ≤ steps d s * (8*d)) (ht : Fintype.card T ≤ 8*b)
    (hv : Fintype.card J ≤ reach m) (hw : Fintype.card T ≤ reach m)
    (hg : g (Fintype.card J) = steps d s) :
    Rated (q.cols g I J T) (reach m) (77*steps d s*w) (steps d s*w) (edge m H) :=
  ⟨(h.cols (unitSteps ..) hi hj ht hg).weaken le_rfl (edge_le d H hs),hi,hv,hw,
   pack (h.cost.inflate (unitSteps ..)).roll.swap hi hj ht⟩

theorem Inner.rated [Numbered T] (h : Inner q (reach m) (8*b) (8*d) w H)
    (hs : s ≤ reach m) (hi : Fintype.card I ≤ reach m)
    (hj : Fintype.card J ≤ 8*b) (ht : Fintype.card T ≤ steps d s*(8*d))
    (hv : Fintype.card J ≤ reach m) (hw : Fintype.card T ≤ reach m) :
    Rated (q.sum I J T (steps d s)) (reach m) (77*steps d s*w) (steps d s*w) (edge m H) :=
  ⟨(h.sum (unitSteps ..) hi hj ht).weaken le_rfl (edge_le d H hs),hi,hv,hw,
    pack (h.cost.inflate (unitSteps ..)) hi hj ht⟩

end Rank2.OnlineRect

