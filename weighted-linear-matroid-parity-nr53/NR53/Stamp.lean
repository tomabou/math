import NR53.Extension

/-! W.1–W.4 and the interface at W.10. A stamp is a zero-gap weak
certificate on a physical extension. No optimality oracle is included.
Bounds on the sizes are always stated in terms of the unextended input. -/
set_option autoImplicit false
namespace NR53
open Finset
variable {F : Type} [Field F] {r p h e : ℕ}
  {A : Mat F r p} {D : Mat F (r+h+h) (p+h)} {P : Prices (r+h+h) e}
  {B : Selection p} {w c : Fin p → ℤ}

structure Stamp (A : Mat F r p) (w : Fin p → ℤ) (B : Selection p)
    (D : Mat F (r+h+h) (p+h)) (P : Prices (r+h+h) e) : Prop where
  basis : CompletePairs A B
  extension : Extension A D
  weak : Weak D (Extra.pay h (fun i => 2*w i)) P
  attained : Weak.lower P = 2*cost w B
  small : 2*h ≤ 5*r

def emptyPrice (r : ℕ) : Prices r 0 :=
  ⟨fun _ => 0,fun _ => ∅,fun _ => 0⟩

theorem first_stamp (y : CompletePairs A B) :
    Stamp (h := 0) A (fun _ => 0) B A (emptyPrice r) := by
  refine ⟨y,trivial_extension _,⟨fun i => Fin.elim0 i,?_⟩,?_,by omega⟩
  · intro i x z _
    simp [Extra.pay_zero,emptyPrice,Prices.edge]
  · simp [Weak.lower,emptyPrice,cost,Prices.total]

namespace Stamp

theorem rows (s : Stamp A w B D P) : r+h+h ≤ 6*r := by have := s.small; omega

theorem complete (s : Stamp A w B D P) :
    Completed D (Extra.encode B univ) ∅ :=
  full_iff_pairs.mpr ((s.extension _ _).mpr ⟨s.basis,rfl⟩)

theorem optimal (s : Stamp A w B D P) : BestBasis A w B := by
  refine ⟨s.basis,fun K y => ?_⟩
  have le := s.weak.bound ((s.extension K univ).mpr ⟨y,rfl⟩)
  rw [s.attained,Extra.pay_sum,cost,cost,← mul_sum] at le
  change 2*cost w B ≤ 2*cost w K at le
  omega

def entry (P : Prices (r+h+h) e) (v : ℕ) : Snapshot (r+h+h) (p+h) e :=
  ⟨∅,univ,∅,P,v⟩

theorem amount (s : Stamp A w B D P) (c : Fin p → ℤ) (v : ℕ) :
    (entry (p := p) P v).amount (Extra.pay h c) = 2*cost w B := by
  rw [← s.attained]
  simp [Snapshot.amount,potential,entry,Weak.lower,cost]

theorem feasible (s : Stamp A w B D P) (v : ℕ)
    (lo : ∀ i, 2*w i ≤ 4*c i) :
    (entry (p := p) P v).valid D (Extra.pay h c) := by
  apply Weak.start
  apply s.weak.mono
  intro i
  change _ ≤ markedCost (Extra.pay h c) ∅ i
  unfold Extra.pay markedCost workCost mark
  simp only [notMem_empty,decide_false,Bool.false_eq_true,ite_false,mul_zero,sub_zero]
  split <;> [apply lo; simp]

theorem gap (s : Stamp A w B D P) (v : ℕ) (up : ∀ i, 4*c i ≤ 2*w i + 12) :
    4*cost (Extra.pay h c) (Extra.encode B (univ : Selection h)) ≤
      (entry (p := p) P v).amount (Extra.pay h c) + 12*(r+h+h:ℕ) := by
  rw [s.amount,Extra.pay_sum,cost,cost,mul_sum,mul_sum]
  have a := sum_le_sum (s := B) (fun i _ => up i)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at a
  have := s.basis.2
  omega

end Stamp
end NR53
