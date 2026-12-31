import Rank2.OnlineShelf.Slots

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
noncomputable section
namespace Rank2.OnlineShelf
open Online Online.Ordinal
open Forest Forest.Bristle Forest.Space Meso.Delay Code Run Internal Internal.Bundle
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}
open scoped Classical
variable {p : ℕ} {Y : Memory m p}

variable [Fintype I] [DecidableEq I] [Field K] [DecidableEq K] {h h' : ℕ}
    {ε D : ℝ} {P : Polynomial ℕ} {e : I → Line m} {r : Bristle.Index Y}
    {g : Gauge K} {U : Matrix I (Line m) K} {L : Matrix (Fin n) (Line m) K}
    {C : Mid m K} {R : EntryTable m p K} {q : Handler m n p a} {x : Held m n p a K}

def charge (Y : Memory m p) (D ε : ℝ) (b k : ℕ) (i : ℕ) :=
  ((locate Y (Ballot.targets Y k) i).map (fee Y D ε b k)).getD 0

theorem total (Y : Memory m p) (D ε : ℝ) (b k : ℕ) :
    (∑ i ∈ Finset.Ico 0 (0+2^OnlineFast.depth 2 m), charge Y D ε b k i) ≤
      5*m*rate D ε b k := by
  let E : Finset ℕ := Finset.Ico 0 (0+2^OnlineFast.depth 2 m)
  let S := Ballot.targets Y k
  have sub : S.image (root Y) ⊆ E := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_Ico.mpr ⟨Nat.zero_le _,fits ..⟩
  have hz : ∀ i ∈ E, i ∉ S.image (root Y) → charge Y D ε b k i = 0 := by
    intro i _ hi
    have ht : ¬ ∃ j ∈ S, root Y j = i := fun h => hi (Finset.mem_image.mpr h)
    simp only [charge,locate,show Ballot.targets Y k = S from rfl,dite_eq_right ht]
    rfl
  rw [← Finset.sum_subset sub hz,Finset.sum_image (unique Y).injOn]
  have hs : (∑ j ∈ S, charge Y D ε b k (root Y j)) = ∑ j ∈ S, fee Y D ε b k j := by
    apply Finset.sum_congr rfl
    intro j hj
    unfold charge
    rw [live _ hj]
    rfl
  rw [hs]
  refine (Finset.sum_le_sum_of_subset (Finset.subset_univ S)).trans ?_
  unfold fee width
  rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,mul_one]
  have ht := total_count_le _ Y.cover.apart
  have hn := Y.cover.bound.trans (Charge.count_le _)
  exact Nat.mul_le_mul_right _ (by omega)

theorem fetched (he : 0 < ε) (hd : 0 < D)
    (hs : Serves q g h h' c b d w D ε P H x L C R)
    (hr : Reduced e U) (hc : Certified Y k e U r) (i : ℕ) :
    Meets ((fetch q r (locate Y (Ballot.targets Y k) i)).run (height g) x)
      (value C r (locate Y (Ballot.targets Y k) i)) (charge Y D ε b k i) (h'+2) := by
  unfold charge
  cases ht : locate Y (Ballot.targets Y k) i with
  | none =>
    have ha : Delivers g (fun (_ _ : Fin 0) => .lit false) x
        (0 : Matrix (Fin 0) (Fin 0) K) 1 2 := fun i => Fin.elim0 i
    exact ha.pack.weaken (by simp [matCost]) (Nat.le_add_left ..)
  | some j =>
    have hj := (located.mp ht).1
    have hm : count (Y.forest.set j) ≤ m := Charge.count_le _
    have hrj := (hc.bound j).trans (block_bound hr _)
    have hp := hs.part (4*count (Y.forest.set j))
      (Line (count (Y.forest.set j))) (Line (r j).1)
      (atLine (Component.points (Y.forest.set j))) (columns Y r j)
        (by unfold width;omega) (by rw [line_size];omega) (by rw [line_size];omega)
    exact hp.weaken (part_le he hd (Ballot.target.mp hj).2) (Nat.le_add_right ..)

theorem collected (he : 0 < ε) (hd : 0 < D)
    (hs : Serves q g h h' c b d w D ε P H x L C R)
    (hr : Reduced e U) (hc : Certified Y k e U r) :
    Meets ((collect q r (Ballot.targets Y k)).run (height g) x)
      (array C r (Ballot.targets Y k)) (5*m*rate D ε b k) (h'+2) :=
  (OnlineBundle.bundle_ok (fetched he hd hs hr hc) (OnlineFast.depth 2 m) 0).weaken
    (total Y D ε b k) le_rfl

end Rank2.OnlineShelf

