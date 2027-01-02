import NR15.Flag.HarborOffer
import NR15.Flag.HarborFilter
import NR15.Tier.MixWrap

/-! Choose precisely those nonpivot arms exceeding the opening
threshold, in the original frame coordinates. -/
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


abbrev dep := warehouse d.x
abbrev world := Branched.start (dep d) 0
abbrev dark := Level.count (world d)
abbrev panel := Profile M (world d) d.τ (Sum.inl : Fin d.t.pairs → _)
def activeAt (j : d.J) := gate < d.blackMass j
def counter (M : Fold.Panel F) : Filter :=
  ((d.n,dark d,gate),Vault.boss M,Market.solo d.t.rows d.x)

variable (p : panel d (M:=M))

include p in
theorem name (i : Fin d.n) :
    Vault.boss M i.val = (Wedge.home d.R i).val :=
  (Vault.axis_name p i).trans (d.c.stack.root.data.hub i)

theorem row_at (i : Fin d.n) :
    Level.row (cabinet (dep d)) d.n i = true ↔ i.val < dark d := by
  simp only [Level.row,Hubs.side,decide_eq_true_eq,Front.small_mem]
  rfl

include p
theorem counted (j : d.J) :
    mass (counter d gate M) (Market.pivot j).val = d.blackMass j := by
  have h : currentPin d.n (cabinet (dep d)) = Wedge.home d.R :=
    (Phys.printed (z:=world d) d.c.stack.root.data).1
  rw [mass,tally,Market.Desk.blackMass,h]
  symm
  refine card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i b
    obtain ⟨t,u⟩ := Bands.in_rows.mp b
    refine mem_filter.mpr ⟨mem_range.mpr ((row_at d i).mp u),?_⟩
    exact (name d p i).trans (congrArg Fin.val (show Wedge.home d.R i = Market.pivot j from t))
  · intro u _ v _ e; exact Fin.ext e
  intro i a
  obtain ⟨l,m⟩ := mem_filter.mp a
  have b : i < dark d := mem_range.mp l
  let v : Fin d.n := ⟨i,b.trans_le p.sound.bound⟩
  refine ⟨v,Bands.in_rows.mpr ⟨?_,(row_at d v).mpr b⟩,rfl⟩
  exact Fin.ext ((name d p v).symm.trans m)

end NR15.Flag.Ordered.Bottom.Pass.Harbor
