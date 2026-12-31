import Rank2.Merge.Slice
import Rank2.StripBound
import Rank2.Internal.Product

/-! Computing the resolvent of a regular displacement. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Merge
open Matrix Transfer Run

variable {K : Type} [Field K] {d c r s u w h b : ℕ} {g : Gauge K}
variable {n t k v m l : ℕ} {ε : ℝ}
open Internal Polynomial Code
variable {P : ℕ[X]} {a : Chart s c u r K} {z : Fin d → K} {x y : Fin s → K}
open Elim
variable [DecidableEq K] {M N G B W : ℕ}
local notation "T" => Block s c

omit [DecidableEq K] in
theorem area_bound {i j : ℕ} (hn : 0 < N) (hi : i ≤ N ∧ j ≤ M ∨ i ≤ M ∧ j ≤ N)
    (hnm : N ≤ M) (hw : w ≤ 9) : matCost i j w ≤ 13*(M*N) := by
  have ht : i*j ≤ M*N := by
    rcases hi with ⟨hi,hj⟩ | ⟨hi,hj⟩
    · exact (Nat.mul_le_mul hi hj).trans_eq (Nat.mul_comm ..)
    · exact Nat.mul_le_mul hi hj
  have hu : i ≤ M*N := (show i ≤ M by omega).trans (Nat.le_mul_of_pos_right _ hn)
  unfold matCost
  rw [mul_add,← mul_assoc]
  calc
    _ ≤ M*N*11 + M*N*2 := Nat.add_le_add (Nat.mul_le_mul ht (by omega))
      (Nat.mul_le_mul_right _ hu)
    _ = _ := by ring

theorem inverse {A : Wire} {I : Type} [Fintype I] [DecidableEq I] {q : Code A (Mat I I)}
    {v : Elim.Solve I I} {R : Matrix I I K} {a : A K}
    (hq : Cost g q a R w h) (hv : Gauss v W (4*N) G) (hi : Fintype.card I ≤ N)
    (hr : IsUnit R) :
    Cost g ((q.seq v).seq .snd) a (R⁻¹ : Matrix I I K) (w+W) (solveH N G h) := by
  obtain ⟨i,Y,⟨_,_,hp⟩,_,hm⟩ := solve_expr hq.expr hv hi
  have he : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det _).mp hr
  have ht := congrArg (fun M => R⁻¹ * M) hp.exact
  simp only [← Matrix.mul_assoc,nonsing_inv_mul _ he,one_mul] at ht
  rw [Matrix.inv_eq_left_inv ht]
  exact ⟨hm.1,hm.2⟩

abbrev Moving (s c u r : ℕ) := Both (Chart s c u r) (Point s)
def changeCode (s c u r : ℕ) : Code (Moving s c u r) (Mat (Block s c) (Block s c)) :=
  .matrix fun i j => if i = j then
    .sub (.atIdx .snd i.1) (.atIdx (.seq (.seq .fst .fst) .fst) i.1) else .lit false

def ident (I : Type) [Fintype I] [DecidableEq I] (A : Wire) : Code A (Mat I I) :=
  .matrix fun i j => .lit (decide (i=j))

theorem identity {I : Type} [Fintype I] [DecidableEq I] {A : Wire}
    (g : Gauge K) (x : A K) :
    Cost g (ident I A) x (1 : Matrix I I K)
      (matCost (Fintype.card I) (Fintype.card I) 1) 2 := by
  apply Cost.matrix
  intro i j
  rw [Matrix.one_apply]
  simpa only [decide_eq_true_eq] using Cost.lit g x (decide (i=j))

theorem change_ok (ha : Low g h (Chart s c u r) a) (hy : Stage.Bounded g h y) :
    Cost g (changeCode s c u r) (a,y) (delta c a.1.1 y)
      (matCost (Fintype.card T) (Fintype.card T) 5) (h+h+3) := by
  have h₀ := Cost.fst (D := Point s) ha y
  have h₁ := Cost.snd (A := Chart s c u r) a (show Low g h (Point s) y from hy)
  apply Cost.matrix
  intro i j
  rw [delta,diagonal_apply]
  split
  · exact (h₁.get i.1).sub (h₀.left.left.get i.1)
  · exact (Cost.lit g (A:=Moving s c u r) (a,y) false).weaken (by omega) (by omega)

def displaceH (M N B G h : ℕ) :=
  prodH M B (h+h+3) (solveH N G (2+prodH M B h (h+h+3)+3))

def displace (u r : ℕ) (mm : MM.Product T T T) (q : Elim.Solve T T) :
    Code (Moving s c u r) (Mat T T) :=
  let Δ := changeCode s c u r
  let C : Code (Moving s c u r) (Mat T T) := .seq .fst (.seq .fst .snd)
  let D := Code.call .minusM (ident T _) (Code.call mm C Δ)
  Code.call mm Δ ((D.seq q).seq .snd)

theorem displace_ok {mm : MM.Product T T T} {q : Elim.Solve T T}
    (hm : MM.Valid mm w B) (hq : Gauss q W (4*N) G)
    (ht : Fintype.card T ≤ N) (hn : 0 < N) (hnm : N ≤ M)
    (ha : Low g h (Chart s c u r) a) (hy : Stage.Bounded g h y) (hl : Legal a.1 y) :
    Cost g (displace u r mm q) (a,y) (res (Matrix.of a.1.2) (delta c a.1.1 y))
      (52*(M*N)+2*w+W) (displaceH M N B G h) := by
  have hi := ht.trans hnm
  have h₀ : Cost g (.seq .fst (.seq .fst .snd) : Code (Moving s c u r) (Mat T T))
      (a,y) (Matrix.of a.1.2) 0 h := ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,ha.1.2⟩
  have hΔ := change_ok ha hy
  have hu := (identity (I:=T) g (A:=Moving s c u r) (a,y)).matSub
    (h₀.matMul hΔ hm hi hi hi)
  have hv := hΔ.matMul (inverse hu hq ht hl) hm hi hi hi
  refine hv.weaken ?_ le_rfl
  unfold Cost.plusW
  have ht₁ := area_bound hn (Or.inl ⟨ht,hi⟩) hnm (by decide : 1 ≤ 9)
  have ht₂ := area_bound hn (Or.inl ⟨ht,hi⟩) hnm (by decide : 5 ≤ 9)
  have ht₃ := area_bound hn (Or.inl ⟨ht,hi⟩) hnm (by decide : 9 ≤ 9)
  omega

end Rank2.Merge
