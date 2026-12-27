import WLMI.ThreadBits.SpineOutput

/-! # Common denominators for factored search inputs -/
noncomputable section
namespace WLMI.ThreadBits
open WLMI.History WLMI.Height WLMI.Model WLMI.Spine WLMI.Delay WLMI.MM WLMI.Layer WLMI.Gauss
open WLMI.Twin (tree Value draw)
open WLMI.PivotBits
open WLMI.PivotBits.TraceCheck (plain cat fork)
open WLMI.PivotBits.Near (Stored Values)
variable {K : Type} [Field K] {g : Gauge K} {n m r k l a b d : ℕ}
    {P : Spine.Panel K n r} {z : Boxes K n k l}

set_option maxRecDepth 4096
set_option maxHeartbeats 230000

def PartCells (x : Half.Part K n m d) (u : K) :=
  Cells (Matrix.of x.1) u ∨ Cells (Matrix.of x.2) u

namespace SpineChecks

theorem full (hp : Table g (Matrix.of P.2) a)
    (hv : Joint g (Values z) b) (i : Fin n) (c : Lab n (n+n)) :
    Table g (Matrix.of (Spine.factors (Spine.arrange i P c) z).2) (a+b+g.loss) := by
  obtain ⟨D,hD,hd,hx⟩ := ((joint_cells _).mpr hp).both hv
  refine ⟨D,hD,hd,?_⟩
  intro e j
  change g.short _ (D * Spine.full _ _ j e)
  unfold Spine.full Half.join
  cases finSumFinEquiv.symm j with
  | inr v => exact hx _ (.inr (.v v e))
  | inl v =>
    dsimp only [Sum.elim]
    unfold Spine.material Half.join
    cases finSumFinEquiv.symm v with
    | inl t =>
      dsimp only [Sum.elim,Spine.arrange,Spine.plan]
      split
      · exact hx _ (.inl ⟨t,_,rfl⟩)
      · rw [mul_zero]; exact g.zero _
    | inr t =>
      simp only [Sum.elim,Spine.arrange,Spine.plan,Wood.map,Matrix.of_apply]
      split_ifs <;> first | rw [mul_zero]; exact g.zero _ | rw [mul_one]; exact hd

theorem parts (hp : Table g (Matrix.of P.2) a) (hs : Joint g (Stored z) b)
    (i : Fin n) (c : Lab n (n+n)) :
    Joint g (PartCells (Spine.factors (Spine.arrange i P c) z))
      (b+(a+(b+2*(b+g.loss+1))+g.loss)+g.loss) := by
  have hl : Joint g (Cells (Matrix.of (Spine.factors (Spine.arrange i P c) z).1)) b := by
    apply hs.sub
    rintro _ ⟨u,v,rfl⟩
    exact storedRow _ u v
  exact hl.both ((joint_cells _).mpr (full hp (PivotBits.Near.values hs) i c))

end SpineChecks
end WLMI.ThreadBits
end
