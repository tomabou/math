import Rank2.Large.Order
import Rank2.Large.CoordScatter
import Rank2.Large.Current
import Rank2.Internal.Displacement

/-! Numerical points during a trial. Different increments have
disjoint supports, so the accumulated point uses only zero and
original alphabet entries. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Finset Module Run Code Scheme Transfer Pencil

variable {m d b j a : ℕ} {I J K O : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [DecidableEq I] [DecidableEq J]
  {α : Site m I J} {W S B : Finset (Fin m)} {p : Zones (Fin m)}
  {M : Matrix I I K} {N : Matrix J J K} {D : Instance m I J K}
  {x : Fin m → K} {y : Fin B.card → K} {g : Gauge K} {z : Fin d → K}
  {Q : Matrix α.Z α.Y K} {L : Matrix O (Line m) K}

structure Position (D : Instance m I J K) (S W : Finset (Fin m)) (x : Fin m → K)
    (g : Gauge K) (b j a : ℕ) : Prop where
  within : Within W x
  sub : W ⊆ S
  size : W.card ≤ j*a
  small : Stage.Bounded g b x
  regular : regular D.C (scales x)
  rank : j ≤ (D.value x).rank

namespace Position

omit [Fintype I] [DecidableEq I] [DecidableEq J] [DecidableEq K] [Online.Address I] [Online.Address J] in
theorem start (D : Instance m I J K) (S : Finset (Fin m)) (g : Gauge K) (hb : 2 ≤ b)
    (a : ℕ) : Position D S ∅ 0 g b 0 a := by
  refine ⟨fun _ _ => rfl,empty_subset _,by simp,fun _ => (height_zero g).trans hb,?_,Nat.zero_le _⟩
  rw [show scales (0 : Fin m → K) = 0 by simp [scales]]
  exact (Transfer.zero D.C).regular

omit [DecidableEq K] [Online.Address I] [Online.Address J] in
theorem advance (hx : Position D S W x g b j a) (hz : Stage.Alphabet g b z)
    (hp : Window D α W x M N Q) (hf : ∃ E, L = E*(M*D.L))
    (hy : Contact.Good L (D.atSite α N x Q).center (D.atSite α N x Q).prior
      (D.atSite α N x Q).right (inflate B y)) (ht : ∀ i, y i ∈ Set.range z)
    (hs : B ⊆ S) (hd : Disjoint B W) (hb : B.card ≤ a) :
    Position D S (W ∪ B) (x + inflate B y) g b (j+1) a := by
  obtain ⟨hr,hv⟩ := hp.gain hf hy
  rw [← Internal.scales_add] at hr hv
  refine ⟨?_,union_subset hx.sub hs,?_,?_,hr,hx.rank.trans_lt hv⟩
  · intro i hi
    rw [Pi.add_apply,hx.within i (fun h => hi (mem_union_left _ h)),
      inflate_within _ _ i (fun h => hi (mem_union_right _ h)),zero_add]
  · rw [Nat.succ_mul]
    exact (card_union_le ..).trans (Nat.add_le_add hx.size hb)
  · intro i
    by_cases hi : i ∈ B
    · rw [Pi.add_apply,hx.within i (disjoint_left.mp hd hi),zero_add]
      obtain ⟨i,rfl⟩ := number_onto hi
      obtain ⟨u,hu⟩ := ht i
      rw [inflate_at,← hu]
      exact hz.2 _
    · rw [Pi.add_apply,inflate_within _ _ i hi,add_zero]; exact hx.small _

def set (B : Finset (Fin m)) : Code (Both (Point m) (Point B.card)) (Point m) :=
  (CompactIndex.compute B).route fun t => CompactIndex.writeBack (fun i => (t.address i).val)

def setCost (k : ℕ) := CompactIndex.fee k + k*4

theorem set_ok (hx : Within W x) (hd : Disjoint B W) (y : Fin B.card → K) (g : Gauge K)
    {k : ℕ} (hk : B.card ≤ k) :
    Meets ((set B).run (height g) (x,y)) (x + inflate B y) (setCost k) 0 := by
  have hu := CompactIndex.compute_ok B (height g) (W := Both (Point m) (Point B.card)) (x,y)
  have hi (i : Fin B.card) : (x + inflate B y) (number B i) = y i := by
    rw [Pi.add_apply,hx _ (disjoint_left.mp hd (number_mem _ _)),zero_add,inflate_at]
  have ho (i : Fin m) (hh : ∀ j, i ≠ number B j) : (x + inflate B y) i = x i := by
    have hn : i ∉ B := by
      intro hi
      obtain ⟨j,hj⟩ := number_onto hi
      exact hh j hj.symm
    rw [Pi.add_apply,inflate_within _ _ i hn,add_zero]
  have hw := CompactIndex.writeBack_ok (number B).injective x y (height g) hi ho
  rw [Fintype.card_fin] at hw
  exact (hu.route (f := fun t => CompactIndex.writeBack (fun i =>
    (t.address i).val)) hw).weaken (Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul hk hk)) (Nat.mul_le_mul_right _ hk)) le_rfl

end Position
end Rank2.Large
