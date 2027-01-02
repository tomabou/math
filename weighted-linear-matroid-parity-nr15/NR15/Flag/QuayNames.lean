import NR15.Flag.QuayOffer

/-! Real tags are read through the actual numerical permutation.
The inverse array is partial, leaving dummy coordinates untouched. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR53 NR53.Phys NR53.Phys.Bands NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier NR15.Tier.Market NR15.Digit NR15.Run
open NR15.Tier.Wire.Reader (cabinet)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {ι : Type*} {T : ι → ℝ} {δ : ℝ}
  {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
  (d : Market.Desk F) (gate : ℕ)
  {M : Fold.Panel F}

open NR53.Branched.Terminal NR15.Trace
abbrev realaddr := Study.addr d.x
abbrev sideOn (i : NR15.Chart.Axis d.t.pairs) := (layout d.τ).leg i
abbrev singleAt := Market.solo d.t.rows d.x
abbrev bossAt := (dep d).1.1.1.2.1

theorem physical (i : Fin d.n) :
    bossAt d i.val = (Wedge.home d.R i).val := d.c.stack.root.data.hub i

theorem at_leg (i : NR15.Chart.Axis d.t.pairs) :
    Study.index (realaddr d) (Study.order i) = (sideOn d i).val := by
  rw [Study.index,Study.quotient,Study.parity]
  rcases i with ⟨i,b⟩
  cases b
  · exact d.correct.names.tip i
  exact d.correct.names.other i

theorem imprint (f : Mem ℕ) (i : NR15.Chart.Axis d.t.pairs) :
    Study.scatter 0 d.t.pairs (realaddr d) f (sideOn d i).val = f (Study.order i) := by
  apply Market.plant_at
  · exact ⟨_,by unfold Study.order leg;split <;> omega,rfl,at_leg d i⟩
  intro l e _ u
  obtain ⟨j,b,rfl⟩ := Market.unpack l e
  rw [show 2*j.val+leg b = Study.order (j,b) from rfl,at_leg d] at u
  have g := (layout d.τ).pair (Fin.ext u)
  subst i
  rfl

theorem real_partner (i : NR15.Chart.Axis d.t.pairs) :
    Study.partner d.t.pairs (realaddr d) (sideOn d i).val =
    (sideOn d (i.1,!i.2)).val := by
  rw [Study.partner,imprint d,Study.quotient]
  have e : decide (Study.order i % 2 = 0) = !i.2 := by
    rcases i with ⟨i,b⟩
    cases b <;> simp [Study.order,leg]
  rw [e]
  rcases i with ⟨i,b⟩
  cases b
  · exact d.correct.names.other i
  exact d.correct.names.tip i

theorem serial (i : Fin d.n) (j : Fin d.t.pairs) (h : d.τ.name i = .inl j) :
    (Study.tags d.t d.x).2 i.val = j.val := by
  obtain ⟨⟨k,b⟩,rfl⟩ := d.τ.place.surjective i
  simp [Reprice.Task.name] at h
  subst k
  exact (imprint d (fun i => i/2) (j,b)).trans (Study.quotient _)

end NR15.Flag.Ordered.Bottom.Pass.Harbor
