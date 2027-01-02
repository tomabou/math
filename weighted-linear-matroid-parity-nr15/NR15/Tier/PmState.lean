import NR15.Tier.PlVersion
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}

namespace Fast
variable {u : Supply F} {k l t p : ℕ} {a b : Fin n}
  {w x y z : Fin u.1.2.1}

open NR53.Postorder Split.Pages Split.Pages.Compressed
open Phys.Bands
variable {c d : Fin k} {I : Type*} {T : I → ℝ}

namespace Segments
variable {r₀ : Fin (ends u).1}

open Phys.Reader.Collect.Balance
variable {M : Mem (Front.Pile F)} {j : Fin (ends u).1} {i : Fin n}


variable {h : Plan n u} {g : Positive n u} {rack : Rack F}

namespace Certified
variable (v : Certified h g (beginAt u j.val) rack)
include v

theorem labels_out (i : Fin n) :
    (stage u M j rack).writeLabels i.val = mark u (finish u j.val+1) i := by
  rw [Stage.writeLabels,at_width h,tab_in _ _ i.isLt,at_enter h,at_last,at_head,
    end_label h g j i ((nonempty j).trans (Nat.le_succ _)) le_rfl]
  change (if _ then _ else rack.1 i.val) = _
  rw [v.labels]
  simp only [Nat.lt_succ_iff]

theorem prices_out (i : Fin n) :
    (stage u M j rack).writePrices i.val = payline u (finish u j.val+1) i := by
  rw [Stage.writePrices,at_width h,tab_in _ _ i.isLt,at_head,
    end_price h g j i ((nonempty j).trans (Nat.le_succ _)) le_rfl,
    delta_last (M:=M) g h.width]
  change (if _ then rack.2.1 i.val + _ else rack.2.1 i.val - _) = _
  rw [v.prices]
  rfl

theorem advance (B : Recovery.Book F) :
    Certified h g (finish u j.val+1) ((stage u M j rack).frame B) := by
  refine ⟨v.labels_out,v.prices_out,?_,?_⟩
  · intro i r
    rw [end_pointer h g j i ((nonempty j).trans (Nat.le_succ _)) le_rfl] at r
    change (stage u M j rack).writeNames i.val = _
    rw [Stage.writeNames,at_head]
    by_cases p : leader u j.val = i.val
    · rw [ite_eq_left ⟨p,Nat.lt_succ_of_le (nonempty j)⟩] at r
      cases r
    rw [store_other _ _ (Ne.symm p)]
    exact v.initial i ((ite_eq_right (not_and_of_not_left _ p)).symm.trans r)
  intro i x r
  rw [end_pointer h g j i ((nonempty j).trans (Nat.le_succ _)) le_rfl] at r
  change (stage u M j rack).writeNames i.val = _
  rw [Stage.writeNames,at_head]
  by_cases p : leader u j.val = i.val
  · rw [ite_eq_left ⟨p,Nat.lt_succ_of_le (nonempty j)⟩] at r
    have e : upper j = x := Fin.ext (congrArg (fun k : Pointer => k.2.1) r)
    rw [p,store_same,←e,pointer_eq h g]
  rw [store_other _ _ (Ne.symm p)]
  exact v.past i x ((ite_eq_right (not_and_of_not_left _ p)).symm.trans r)

theorem old_ptr (o : Covers u j w) (i : Fin n) (x : Fin u.1.2.1)
    (p : slot u (beginAt u j.val) i = (true,x.val,0)) :
    rack.2.2.1 i.val = (schedule h g).redirect w x := by
  have z : (schedule h g).band x ≠ (schedule h g).band w := by
    intro e
    have t := (schedule h g).left x
    rw [e,show (schedule h g).band w = j from unique o] at t
    exact (slot_age h p).not_ge t
  rw [Schedule.redirect,ite_eq_right z,v.past _ _ p]

theorem leaf (o : Covers u j w) (i : Fin n) (p : slot u w.val i = leafPtr i) :
    (stage u M j rack).trail w.val i.val = leafPtr i := by
  rw [Stage.trail,at_base,at_head]
  rw [end_pointer h g j i o.1 (o.2.trans (Nat.le_succ _))] at p
  by_cases z : beginAt u j.val = w.val
  · rw [ite_eq_left z]
    rw [ite_eq_right (by omega)] at p
    exact v.initial _ p
  have e : leader u j.val ≠ i.val := by
    intro r
    rw [ite_eq_left ⟨r,lt_of_le_of_ne o.1 z⟩] at p
    cases p
  rw [ite_eq_right z,store_other _ _ (Ne.symm e)]
  rw [ite_eq_right (not_and_of_not_left _ e)] at p
  exact v.initial _ p

theorem branches (o : Covers u j w) (i : Fin n) (x : Fin u.1.2.1)
    (p : slot u w.val i = (true,x.val,0)) :
    (stage u M j rack).trail w.val i.val = (schedule h g).redirect w x := by
  rw [Stage.trail,at_base,at_head]
  rw [end_pointer h g j i o.1 (o.2.trans (Nat.le_succ _))] at p
  by_cases z : beginAt u j.val = w.val
  · rw [ite_eq_left z]
    rw [ite_eq_right (by omega)] at p
    exact v.old_ptr o _ _ p
  rw [ite_eq_right z]
  by_cases e : leader u j.val = i.val
  · have y := lt_of_le_of_ne o.1 z
    rw [ite_eq_left ⟨e,y⟩] at p
    have l : w.val-1 = x.val := congrArg (fun q : Pointer => q.2.1) p
    have f := o.2
    have t : Covers u j x := ⟨by omega,by omega⟩
    let q := schedule h g
    have b : q.band w = j := unique o
    have a : q.band x = j := unique t
    rw [e,store_same,Schedule.redirect,ite_eq_left (a.trans b.symm),q.low_ptr (q.minlow w)]
    rw [Schedule.base,b]
    rfl
  rw [store_other _ _ (Ne.symm e)]
  rw [ite_eq_right (not_and_of_not_left _ e)] at p
  exact v.old_ptr o _ _ p

end Certified
end Segments
end Fast
end NR53.Recovery.Mid.Fir
