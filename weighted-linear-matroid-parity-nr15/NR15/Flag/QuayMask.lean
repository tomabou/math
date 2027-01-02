import NR15.Flag.Quay

/-! A dummy component has only its pivot and one exposed
mate. Its nonpivot never receives a flag coordinate. -/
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


theorem mate (i : Fin d.n) (h : d.f (Wedge.home d.R i))
    (u : i ≠ Wedge.home d.R i) : i = d.m (Wedge.home d.R i) := by
  rcases d.R.cover i with e | ⟨k,rfl⟩
  · exact (u e).elim
  exact (d.c.aux.single _ h).only k (d.R.own _).symm

theorem large_private (j : d.H) (h : d.R.Broad j) : j ∈ others d.R d.f := by
  intro s
  obtain ⟨i,k,a,b,t,y,e⟩ := h.two
  have l (i) (a : d.R.ofAxis i = j) (u : i ≠ d.R.hub j) : i = d.m (d.R.hub j) := by
    have eq : Wedge.home d.R i = d.R.hub j := congrArg _ a
    rw [← eq]
    exact mate d i (eq.symm ▸ s) (u ∘ (·.trans eq))
  exact e ((l _ a t).trans (l _ b y).symm)

theorem singleton (i : Fin d.n) (h : i ≠ Wedge.home d.R i)
    (m : Market.solo d.t.rows d.x i.val = false) : d.R.ofAxis i ∈ others d.R d.f := by
  intro u
  obtain ⟨k,l⟩ := d.c.pins.all _ u
  have v : i ∈ d.singles :=
    Branched.member.mpr ⟨k,notMem_empty _,(congrArg d.m l).trans (mate d i u h).symm⟩
  have w := (d.singles_iff i).mpr v
  rw [m] at w
  contradiction

variable (p : panel d (M:=M))
include p
theorem chose (i : Fin d.n) :
    flags (counter d gate M) i.val = true ↔ ¬Mixed.Raw (activeAt d gate) i := by
  rw [flags_iff _ i.isLt]
  change i.val ≠ Vault.boss M i.val ∧ Market.solo d.t.rows d.x i.val = false ∧
    gate < mass (counter d gate M) (Vault.boss M i.val) ↔ _
  rw [name d p i,ne_eq,Fin.val_inj]
  constructor
  · rintro ⟨t,u,h⟩ m
    let j : d.J := ⟨_,singleton d _ t u⟩
    have b : activeAt d gate j := h.trans_eq (counted d gate p j)
    exact t (m j b rfl)
  intro m
  unfold Mixed.Raw at m
  push Not at m
  obtain ⟨j,a,b,t⟩ := m
  have e : Wedge.home d.R i = Market.pivot j := congrArg d.R.hub b
  rw [e,counted d gate p j]
  refine ⟨t,Bool.eq_false_iff.mpr ?_,a⟩
  intro v
  exact d.private_axis i ((d.singles_iff i).mp v) (b.symm ▸ j.property)

theorem flagged : Mask (activeAt d gate) (flags (counter d gate M)) := by
  intro i
  rw [Bool.eq_false_iff,ne_eq,chose d gate p i,not_not]

end NR15.Flag.Ordered.Bottom.Pass.Harbor
