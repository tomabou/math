import WLMI.ThreadBits.SurveyEnds
import WLMI.ThreadBits.SurveyRestore
import WLMI.ThreadBits.SurveyRoute
import WLMI.ThreadBits.SpineBefore

/-! # A complete portal call with arbitrary input prices and every tape -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace WLMI.ThreadBits.Scanning
open History Height LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (tree Joint Value)
open PivotBits.TraceCheck (plain cat fork)
variable {K X : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n r l t a b c u J j k g D m i s d e h N L : ℕ}
  {O : Origin K l r} {x y : History.V}


theorem ends (L : Laws C) (R : RunsPair C) (G : Three.Gear n N h k) (d l : ℕ) :
    Ends C (tree (Portal.run (K:=K) G d l).body) (seekCost n N h k+(h+1)) :=
  Ends.seq L R (Easy.fst (Easy.after rfl (middle G d l)) rfl)
    (Ends.seq L R (renew G d l) (Ends.last (fun _ hj x => restore L G hj x)))

theorem portal (L : Laws C) (R : RunsPair C) (G : Three.Gear n N h k) (l : ℕ)
    (x : Portal.Opening K n d) (hx : PivotBits.Joint C.g (PartCells x.2.1) b) :
    JTrace C (b+portalCost N h k) (Portal.run G d l) ((SpineChecks.opening C G d l).repr x) := by
  obtain ⟨w,hw,hv,hq⟩ := hx
  have h := Twin.Proofs.WLMI.Portal.run (shadow C) G d l
  have hg : Good C w b ((jetDomain h).repr x) := by
    simp only [jetDomain,Twin.pair,Twin.vec,Twin.Cells.repr,Twin.same,Twin.Plain.repr,
      shadow,Twin.base,Twin.includeScalar_self,good_prod,good_field,good_array]
    have op (u : Option (Fin (n+n))) : Good C w b ((Twin.opt Twin.same).repr u) := by
      cases u <;> first | exact good_empty | exact good_some.mpr good_nat
    repeat' first | exact good_nat | exact good_real | exact op _ | constructor | intro i |
      exact hq _ (.inl ⟨_,_,rfl⟩) | exact hq _ (.inr ⟨_,_,rfl⟩)
  have hz := Ends.jet (ends L R G d l) h hw hv (x:=x) hg
  have hi : convert C (jetDomain h) = SpineChecks.opening C G d l := by
    simp only [jetDomain,SpineChecks.opening,convert_pair,convert_vec,convert_opt,convert_base]
    rfl
  rw [show (SpineChecks.opening C G d l) = _ from hi.symm]
  exact hz.mono (by have := cost_le G; omega)

theorem portal_le (L : Laws C) (R : RunsPair C) (G : Three.Gear n N h k)
    (hj : b+portalCost N h k ≤ j) : SpineChecks.PortalCost C G l b j :=
  fun _ x hx => (portal L R G l x hx).mono hj

end WLMI.ThreadBits.Scanning
