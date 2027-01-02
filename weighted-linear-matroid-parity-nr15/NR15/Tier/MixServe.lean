import NR15.Tier.MixBand
/-! The mixed-star algorithm at a prescribed cap. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
open NR15.Flag.Ordered NR15.Root
namespace BandCost
open NR15.Cost
variable {I : Type*} (a : I → Hybrid F) {d : ℕ} {μ : ℝ}
  (α : Passes F (beta d+μ)) (β : SignedTerminal.Solver α)
  {N R G : I → ℕ} (m : 0 < μ)
  (v : ∀ i, Limits (a i) d (N i) (R i) (G i))


abbrev bill (N R G : I → ℕ) (i : I) := fee d μ (Desk.degree α β) (N i) (R i) (G i)
abbrev input (R G : I → ℕ) (i : I) := ((Mixer.base a i,(a i).w),R i,G i)
abbrev result (R : I → ℕ) (i : I) := (Mixer.maps a α β i,Mixer.output a α β R i)
abbrev waits (i : I) := (a i).a.d.t.limit α.delay

theorem degree : 1 ≤ Desk.degree α β := by unfold Desk.degree;omega

include m v

theorem budget : Budget (bill α β N R G) := fun i => (v i).budget m _

theorem prepare : Paid F (input a R G) (Mixer.request a R) (bill α β N R G) := by
  have u := Paid.input (F:=F) (a:=input a R G) (T:=bill α β N R G)
  have z := u.snd.seq (paid_selectGate F d R G
    (budget a α β m v) (fun i => (v i).covers m _))
  have y : Paid F (input a R G) (fun i => (a i).a.gate) (bill α β N R G) :=
    z.congr (fun i => (v i).gate.symm)
  exact ((u.fst.fst.pair y).pair u.fst.snd).pair u.snd.fst

theorem decode (y : I → Port.Answer) :
    Paid F (Mixer.decodeReq a α β y) (fun i => (a i).answer α β (y i)) (bill α β N R G) :=
  (Mixer.pay_decode a α β m (fun i => (v i).bounds) y).grow 34
    (fun i => by simpa using (v i).thin m (degree α β))

variable {j q : I → ℕ} {c : ℕ}
  (u : ∀ i, Restart.Short (warehouse (a i).a.d.x) (j i * Rounds.increment (q i)))
  (l : ∀ i, j i ≤ c*((a i).a.d.t.pairs+(a i).a.d.t.rows))
  (e : ∀ i, q i ≤ c*((a i).a.d.t.pairs+(a i).a.d.t.rows))
include u l e

theorem display :
    Paced F (input a R G) (result a α β R) (bill α β N R G) (waits a α) := by
  have h : 3/2 ≤ beta d+μ := by linarith [beta_gt d]
  have t := Mixer.display a α β m (fun i => (v i).bounds) h u l e
  refine ((prepare a α β m v).paced _).seq (t.grow 36 ?_)
  intro i
  have r := add_le_add ((v i).wide m (Desk.degree α β)) ((v i).thin m (degree α β))
  exact r.trans_eq (by unfold bill;norm_num;ring)

end BandCost
end NR15.Tier.Market
