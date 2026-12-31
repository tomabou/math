import Rank2.Forest.BristleSelect
import Rank2.Meso.DelayedSpeed

/-! Reading current complementary strips by the delayed rectangular
kernel. Work is linear in the sum of the sizes of all trees, with a
quarter-power loss in the largest inspected size. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Bristle
open Elim Code Run Polynomial Thin Internal Space Canvas Meso.Cache Meso.Delay
open scoped Classical

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K]
    {m p k n c h b d w H a h' : ℕ} {ε D : ℝ} {P : ℕ[X]}
    {Y : Memory m p} {e : I → Line m} {r : Index Y}
    {g : Gauge K} {U : Matrix I (Line m) K}
    {L : Matrix (Fin n) (Line m) K} {C : Mid m K} {R : EntryTable m p K}
    {q : Handler m n p a} {x : Held m n p a K}

def rate (D ε : ℝ) (b k : ℕ) :=
  ⌈D*((b:ℝ)+width (4*k))*(width (4*k):ℝ)^(1/4+ε)⌉₊ + 4

theorem part_le {s : ℕ} (he : 0 < ε) (hd : 0 < D) (hs : s ≤ k) :
    partW D ε b (4*s) ≤ width (4*s)*rate D ε b k := by
  have ht : 0 < width (4*s) := by unfold width; omega
  have hm : (width (4*s):ℝ) ≤ width (4*k) := by
    exact_mod_cast (show width (4*s) ≤ width (4*k) by unfold width; omega)
  unfold partW rate
  apply Nat.ceil_le.mpr
  push_cast
  rw [show 5/4+ε = 1+(1/4+ε) by ring,Real.rpow_add (by positivity),Real.rpow_one]
  conv_lhs => rw [← mul_assoc,mul_comm _ (width (4*s):ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine le_trans ?_ ((Nat.le_ceil _).trans (le_add_of_nonneg_right (by positivity)))
  gcongr

def cols (r : Index Y) (j : Y.nodes) : Finset (Line m) :=
  Finset.univ.image (r j).2

theorem col_size (r : Index Y) (j : Y.nodes) : (needs Y (cols r j)).card ≤ 2*(r j).1 := by
  apply (needs_card ..).trans
  exact Nat.mul_le_mul_left _ (Finset.card_image_le.trans (by simp))

abbrev Panels (r : Index Y) (j : Y.nodes) :=
  Mat ↥(lines (Y.forest.set j)) ↥(needs Y (cols r j))

def pullOn (q : Handler m n p a) (r : Index Y) (S : Finset Y.nodes) (j : Y.nodes) :
    Flow (Held m n p a) (fun _ : Unit => Panels r j) :=
  if j ∈ S then
    .send () (q.part (4*count (Y.forest.set j)) _ _ Subtype.val Subtype.val)
  else
    .send () (matrix fun _ _ => .lit false)

def pull (q : Handler m n p a) (k : ℕ) (r : Index Y) (j : Y.nodes) :
    Flow (Held m n p a) (fun _ : Unit => Panels r j) :=
  pullOn q r (Ballot.targets Y k) j

def Expected (r : Index Y) (C : Mid m K) (j : Y.nodes) (_ : Unit) (z : Panels r j K) :=
  z = C.submatrix Subtype.val Subtype.val

def fee (Y : Memory m p) (D ε : ℝ) (b k : ℕ) (j : Y.nodes) :=
  width (4*count (Y.forest.set j))*rate D ε b k

theorem pulled (he : 0 < ε) (hd : 0 < D) (hs : Serves q g h h' c b d w D ε P H x L C R)
    (hr : Reduced e U) (hc : Certified Y k e U r) (j : Y.nodes) :
    Arrives g (pull q k r j) x (Expected r C j) (fee Y D ε b k j) (h'+2) := by
  have hl := lines_card (Y.forest.set j)
  have hm : count (Y.forest.set j) ≤ m := Charge.count_le _
  have hcol := col_size r j
  unfold pull pullOn
  split
  · next hj =>
    have ht := (hc.bound j).trans (block_bound hr _)
    have hp := hs.part (4*count (Y.forest.set j)) ↥(lines (Y.forest.set j))
      ↥(needs Y (cols r j)) Subtype.val Subtype.val (by unfold width; omega)
        (by rw [Fintype.card_coe]; omega) (by rw [Fintype.card_coe]; omega)
    exact Arrives.send (hp.weaken (part_le he hd (Ballot.target.mp hj).2)
      (Nat.le_add_right ..)) rfl
  · next hj =>
    have hz : Fintype.card ↥(needs Y (cols r j)) = 0 := by
      rw [Fintype.card_coe]
      rw [hc.empty j hj] at hcol
      omega
    have ha : Delivers g (fun _ _ => .lit false) x
        (C.submatrix (Subtype.val : ↥(lines (Y.forest.set j)) → _)
          (Subtype.val : ↥(needs Y (cols r j)) → _)) 1 2 := by
      have hi := Fintype.card_eq_zero_iff.mp hz
      exact fun _ t => isEmptyElim t
    refine Arrives.send (ha.pack.weaken ?_ (Nat.le_add_left ..)) rfl
    rw [hz,Fintype.card_coe,hl]
    unfold matCost fee rate width
    rw [mul_add (1+_)]
    omega

abbrev Cabinet (r : Index Y) :=
  Vault (fun _ => Unit) (Panels r) Finset.univ.toList

def readOn (q : Handler m n p a) (r : Index Y) (S : Finset Y.nodes) :
    Flow (Held m n p a) (fun s : Cabinet r => s.wire) :=
  Flow.vault (L := fun _ => Unit) (V := Panels r) (pullOn q r S) Finset.univ.toList

def readAll (q : Handler m n p a) (k : ℕ) (r : Index Y) :
    Flow (Held m n p a) (fun s : Cabinet r => s.wire) :=
  readOn q r (Ballot.targets Y k)

theorem read_all (he : 0 < ε) (hd : 0 < D) (hs : Serves q g h h' c b d w D ε P H x L C R)
    (hr : Reduced e U) (hc : Certified Y k e U r) :
    Arrives g (readAll q k r) x (Stored g (Expected r C))
      (5*m*rate D ε b k) (h'+2) := by
  have ha := Arrives.vault (L := fun _ => Unit) (V := Panels r)
    (P := Expected r C) (w := fee Y D ε b k) (f := pull q k r)
    (pulled he hd hs hr hc) Finset.univ.toList
  rw [Finset.sum_map_toList] at ha
  refine ha.weaken ?_ le_rfl
  unfold fee width
  rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,mul_one]
  have ht := total_count_le _ Y.cover.apart
  have hn := Y.cover.bound.trans (Charge.count_le _)
  exact Nat.mul_le_mul_right _ (by omega)

end Rank2.Forest.Bristle

