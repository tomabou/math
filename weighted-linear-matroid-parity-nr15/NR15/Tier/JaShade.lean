import NR15.Tier.WnPages
import NR15.Tier.XhClean
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual
open Finset Matrix Module Skew Skew.Hubs Front Wedge Wedge.Spin Phys Classical Packing
open Phys.Bands Wedge.Spin.Fold Phys.Reader Branched Branched.Reduce
open Postorder Postorder.Split Contacts.Remap
variable {F : Type} [Field F] [DecidableEq F] {n m c l k o d i j t e : ℕ}
  {κ κ' : Replace.Packet F} {lit : Mem Bool} {g h : Fin n → Bool}
  {x : Postorder.Job F} {δ : Postorder.Split.Table}


theorem retie_side (v : Pages.ValidInput lit x []) (h : k < x.count)
    [NeZero x.width] :
    colors x.width lit (Old.pin x.width x.refreshed k) =
      colors x.width lit (Old.pin x.width x.1 k) := by
  obtain ⟨_,_,_,_,_,_,_,_,p,_⟩ := v.licensed
  obtain ⟨i,j,q⟩ := p.point h
  obtain ⟨xs,_,d,u⟩ := q.side
  have e : xs = [] := List.eq_nil_iff_forall_not_mem.mpr fun a b => by simpa using ((d _).mp b).2
  rw [e] at u
  have s : Pages.sides lit x j = Pages.sides lit x i := by
    simpa [onSide,weight] using u
  have a : (x.1.2.1.2 k).1 = i.val := q.pivot
  have b : (x.solve.1.1 k).1 = j.val := q.selected
  have z : Old.pin x.width x.refreshed k = j := by
    change (if p : (x.newFlags k).1 < x.width then (⟨_,p⟩ : Fin x.width) else 0) = j
    simp [Postorder.Job.newFlags,tab_in _ _ h,b,j.isLt]
  rw [z,show Old.pin x.width x.1 k = i by simp [Old.pin,a,i.isLt]]
  cases c : colors x.width lit i <;> cases d : colors x.width lit j <;>
    simp [Pages.sides,Branched.signs,c,d] at s ⊢

theorem short_job (v : Pages.ValidInput lit x []) [NeZero x.width]
    (h : Coat.Short (colors x.width lit) x.1) :
    Coat.Short (colors x.width lit) x.refreshed := by
  intro k a l b e q
  have y : k < x.count := a
  have z : l < x.count := b
  rw [retie_side v y,retie_side v z] at q
  apply h k a l b _ q
  change Peel.zone x.width x.refreshed k = Peel.zone x.width x.refreshed l at e
  rw [Forest.fresh_zone _ _ y,Forest.fresh_zone _ _ z] at e
  exact e

end NR15.Radius
