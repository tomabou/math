import NR15.Tier.OfSync
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Reel
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Filtered NR15.Log
open Branched Branched.Refill Postorder Postorder.Split Contacts.Remap
open NR53.Repair.Actual.Middle.Transit
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l b t r a d o j : ℕ} [NeZero n]
  {i : Fin n} {e : Fin m ↪ Fin n} {c : Postorder.Split.Table}
  {κ κ' : Replace.Packet F} {μ : Fin n → Prop}
  {u : Moves F} {z : Log.Book F} {p : Mem ℕ} {x : Grid F}
  {A B G : Matrix (Fin n) (Fin n) F}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}

variable {L L' : Log.Pair F} {U V : Set (Fin n)} {A' B' D : Matrix (Fin n) (Fin n) F}


structure Buffered (U : Set (Fin n)) (G A B : Matrix (Fin n) (Fin n) F)
    (L : Log.Pair F) : Prop where
  old : Log.Valid n L.1
  new : Log.Valid n L.2
  oldZone : Forest.Block U (product n L.1)
  newZone : Forest.Block U (product n L.2)
  units : IsUnit (product n L.1) ∧ IsUnit (product n L.2)
  common : ∃ C, A = C * product n L.1 ∧ B = C * product n L.2 ∧ IsUnit C ∧ Commute C G

namespace Buffered
theorem blank : Buffered U G 1 1 (Log.blank F) := by
  have a : Log.Valid n (Log.empty F) := ⟨fun i g => (Nat.not_lt_zero i g).elim⟩
  exact ⟨a,a,trivial_block,trivial_block,⟨isUnit_one,isUnit_one⟩,1,
    (Matrix.one_mul _).symm,(Matrix.one_mul _).symm,isUnit_one,Commute.one_left _⟩

theorem take (h : Buffered U G A B L)
    (p : Log.Valid n L'.1) (q : Log.Valid n L'.2)
    (b : product n L'.1 = product n L.1 * A') (d : product n L'.2 = product n L.2 * B')
    (u : IsUnit A') (v : IsUnit B') (e : Forest.Block V A') (f : Forest.Block V B')
    (r : Disjoint U V) : Buffered (U ∪ V) G (A*A') (B*B') L' := by
  refine ⟨p,q,b.symm ▸ h.oldZone.mul e r,d.symm ▸ h.newZone.mul f r,
    ⟨b.symm ▸ h.units.1.mul u,d.symm ▸ h.units.2.mul v⟩,?_⟩
  obtain ⟨C,x,y,s,z⟩ := h.common
  exact ⟨C,by rw [x,b,Matrix.mul_assoc],by rw [y,d,Matrix.mul_assoc],s,z⟩

theorem skip (h : Buffered U G A B L)
    (e : A' = B') (v : Forest.Block V A') (p : IsUnit A') (q : Commute A' G)
    (r : Disjoint U V) : Buffered (U ∪ V) G (A*A') (B*B') L := by
  refine ⟨h.old,h.new,h.oldZone.widen Set.subset_union_left,h.newZone.widen Set.subset_union_left,
    h.units,?_⟩
  obtain ⟨C,x,y,s,z⟩ := h.common
  refine ⟨C*A',?_,?_,s.mul p,z.mul_left q⟩
  · rw [x,Matrix.mul_assoc,h.oldZone.comm v r,Matrix.mul_assoc]
  rw [y,← e,Matrix.mul_assoc,h.newZone.comm v r,Matrix.mul_assoc]

theorem finish (h : Buffered U G A B L) (q : B*D=G*A) :
    D = (product n L.2)⁻¹ * G * product n L.1 := by
  obtain ⟨C,x,y,s,z⟩ := h.common
  rw [x,y,Matrix.mul_assoc,← Matrix.mul_assoc G,z.symm.eq,Matrix.mul_assoc C G] at q
  have k := s.mul_left_cancel q
  rw [Matrix.mul_assoc,← k,← Matrix.mul_assoc,Matrix.nonsing_inv_mul,Matrix.one_mul]
  exact (Matrix.isUnit_iff_isUnit_det _).mp h.units.2

end Buffered
end NR15.Reel
