import Rank2.Forest.Canvas

/-! Bounding the number of retained and missing cells in a full
set of complementary projection panels. Newly added rows and new
columns are charged independently. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Canvas
open Internal Space Matrix Meso.Cache Charge
open scoped Classical

variable {m p n t : ℕ} {I T K : Type} [Fintype I] [Fintype T] [Field K]
    {A A' : Wire} {Y Z : Memory m p} {e : I → Line m} {q : T → Line m}
    {l : Stands A Y e} {u : Stands A' Z (Sum.elim e q)} {r : Renovate Y Z e q}
    {C D : Mid m K} {b d : Right m K} {S : Finset Y.nodes}

def total (m n : ℕ) := (2*m)*(2*n)

theorem size (l : Stands A Y e) :
    (∑ i, (region l (some i)).card) ≤ total m (Fintype.card I) := by
  have he (i : Y.nodes) : (region l (some i)).card ≤ 2*m*(requested l (some i)).card := by
    rw [region,rect_card]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Charge.count_le _))
  apply (Finset.sum_le_sum (fun i _ => he i)).trans
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ (requested_total l)

def newWidth (r : Renovate Y Z e q) (S : Finset Y.nodes) :=
  2*(3*Renovate.steps T Y Z) + (novel r.home S).card

theorem widths (hu : Renovate.New r l u)
    (hb : Bond r.home S C D b d) (hy : Y.Canonical b) (hz : Z.Canonical d)
    (hd : Live Z.forest.active d) (j : Z.nodes) :
    (requested u (some j) \ requested l (r.source j)).card ≤ newWidth r S :=
  (needs_added hb hy hz hd _ _).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hu j)) _)

def newCells (m n a k : ℕ) := (2*a)*(2*n) + (2*m)*k

theorem fresh (r : Renovate Y Z e q) (l : Stands A Y e) (u : Stands A' Z (Sum.elim e q))
    (hw : ∀ j, (requested u (some j) \ requested l (r.source j)).card ≤ t) :
    (∑ j, (region u (some j) \ region l (r.source j)).card) ≤
      newCells m (Fintype.card (I ⊕ T)) (added Y Z + number (rise Y Z)) t := by
  let a := added Y Z + number (rise Y Z)
  have he (j : Z.nodes) :
      (region u (some j) \ region l (r.source j)).card ≤
      2*a*(requested u (some j)).card + 2*count (Z.forest.set j)*t := by
    unfold region
    apply (rect_diff ..).trans
    exact Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (r.carry.donors j)))
      (Nat.mul_le_mul_left _ (hw j))
  apply (Finset.sum_le_sum (fun i _ => he i)).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,← Finset.mul_sum]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (requested_total u))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (total_count_le _ Z.cover.apart)))

def bill (m n a k w d : ℕ) := total m n * (d+2) + newCells m n a k * w

theorem billed (r : Renovate Y Z e q) (l : Stands A Y e) (u : Stands A' Z (Sum.elim e q))
    (w d : ℕ) (hw : ∀ j, (requested u (some j) \ requested l (r.source j)).card ≤ t) :
    (∑ j, ((region u (some j)).card*(d+2) + (region u (some j) \ region l (r.source j)).card*w))
      ≤ bill m (Fintype.card (I ⊕ T)) (added Y Z + number (rise Y Z)) t w d := by
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (size u))
    (Nat.mul_le_mul_right _ (fresh r l u hw))

end Rank2.Forest.Canvas
