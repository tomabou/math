import NR15.Tier.MarketLocal

/-! The realized global family, its local labels, and the numerical
order of each part's slots. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
namespace Desk
variable (d : Desk F) (α : Passes F σ) (β : SignedTerminal.Solver α)

abbrev outcome (i : d.J) := (d.localize i).output α β
abbrev data (i : d.J) := (d.localize i).finish α β
abbrev result (i : d.J) := (d.localize i).proof α β
abbrev Y (i : d.J) := Fin (d.outcome α β i).1
abbrev tags (i : d.J) := (d.localize i).localLabels (d.outcome α β i)
abbrev labels (i : d.J) (y : d.Y α β i) := (d.tags α β i y).map (d.pick i)
abbrev localVector (i : d.J) (y : d.Y α β i) := vector (d.box i) (d.data α β i) y.val
def v (i : d.J) (y : d.Y α β i) := gather F (d.lift i) (d.localVector α β i y)

theorem read_card (i : d.J) (y : d.Y α β i) :
    (slips (d.data α β i) y.val).1.1 = (d.labels α β i y).card := by
  rw [(d.result α β i).records,ledger_card]
  exact (card_map (f:=d.pick i) (s:=d.tags α β i y)).symm

theorem read_label (i : d.J) (y : d.Y α β i) :
    Sparse.touched d.t.pairs (slips (d.data α β i) y.val).1 = d.labels α β i y := by
  rw [(d.result α β i).records]
  exact ledger_global _ (d.pick i) (fun _ => rfl) _ y

theorem read_blank (i : d.J) (y : d.Y α β i) :
    (slips (d.data α β i) y.val).1.1 = 0 ↔ d.labels α β i y = ∅ := by
  rw [d.read_card,card_eq_zero]

theorem lift_value (i : d.J) (y : d.Y α β i) (j : Axis (d.box i)) :
    d.v α β i y (d.lift i j) = d.localVector α β i y j :=
  gather_tag (d.lift i).injective _ _

theorem lift_zero (i : d.J) (y : d.Y α β i) (j : Fin d.n) (e : d.R.ofAxis j ≠ i.val) :
    d.v α β i y j = 0 :=
  gather_miss (mt ((d.part i).axis _).mp e) _

theorem empty_vector (i : d.J) (y : d.Y α β i) (e : d.labels α β i y = ∅) :
    d.v α β i y = axis F (pivot i) := by
  have h : d.tags α β i y = ∅ :=
    (blank (d.result α β i) y).mp ((d.read_blank α β i y).mpr e)
  funext k
  by_cases m : d.R.ofAxis k = i.val
  · obtain ⟨u,rfl⟩ := ((d.part i).axis _).mpr m
    refine (d.lift_value α β i y u).trans ?_
    refine (at_blank (d.result α β i) y h u).trans ?_
    simp only [axis,Pi.single_apply]
    rfl
  rw [d.lift_zero α β i y k m]
  have t : k ≠ pivot i := fun r => m (r.symm ▸ d.R.own i.val)
  simp [axis,t]

theorem arm_vector (i : d.J) (y : d.Y α β i) (e : d.labels α β i y ≠ ∅) :
    ∃ t : F, t ≠ 0 ∧ d.v α β i y = t • exactArms d.raw (d.labels α β) i y := by
  have h : d.tags α β i y ≠ ∅ :=
    fun p => e ((d.read_blank α β i y).mp ((blank (d.result α β i) y).mpr p))
  obtain ⟨t,p,a⟩ := at_arm (d.result α β i) y h
  refine ⟨t,p,?_⟩
  funext k
  by_cases m : d.R.ofAxis k = i.val
  · obtain ⟨u,rfl⟩ := ((d.part i).axis _).mpr m
    refine (d.lift_value α β i y u).trans ?_
    exact a u
  have b : exactArms d.raw (d.labels α β) i y k = 0 :=
    not_ne_iff.mp fun l => m (d.deployed.pure.free i _ k l).2
  rw [d.lift_zero α β i y k m,Pi.smul_apply,b,smul_zero]

theorem tiers (i : d.J) : Tiers F (d.raw i) Finset.card (d.labels α β i) :=
  (d.part i).tiers d.deployed.pure (d.result α β i).tiers

theorem candidates :
    ∃ o, Candidates d.O d.raw o (d.v α β) (d.labels α β) (levels (d.labels α β)) :=
  d.deployed.pure.rescaled (d.tiers α β) (d.arm_vector α β)

theorem extents (i : d.J) : (d.outcome α β i).1 = 2*pairs (d.box i) :=
  (d.result α β i).length

def place (i : d.J) : d.Y α β i ≃ Axis (d.box i) :=
  (finCongr (d.extents α β i)).trans (number (d.box i)).symm

theorem place_eq (i : d.J) (y : d.Y α β i) :
    (number (d.box i) (d.place α β i y)).val = y.val := by
  simp [place]

end Desk
end NR15.Tier.Market
