import NR15.Tier.VgExpose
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
namespace BandCost.Bare
open NR15.Cost
variable {I : Type*} (a : I → Hybrid F) {d : ℕ} {μ : ℝ}
  (K : I → Grid F) (good : ∀ i, Window.Stored (warehouse (a i).a.d.x) (K i))
  (α : Passes F σ) (β : SignedTerminal.Solver α)
  {N R G : I → ℕ} (s : Boot.Safe d σ μ)
  (v : ∀ i, Limits (a i) d (N i) (R i) (G i))


abbrev bill (d : ℕ) (μ : ℝ) (N R G : I → ℕ) (i : I) := fee d μ (Desk.degree α β) (N i) (R i) (G i)
abbrev input (R G : I → ℕ) (i : I) := (((Erased.base a i,K i),(a i).w),R i,G i)
abbrev result (R : I → ℕ) (i : I) := (Erased.maps a α β i,Erased.output a α β R i)
abbrev waits (i : I) := (a i).a.d.t.limit α.delay

theorem degree : 1 ≤ Desk.degree α β := by unfold Desk.degree;omega

include s v

theorem budget : Budget (bill α β d μ N R G) := fun i => (v i).budget s.pos _

theorem prepare : Paid F (input a K R G) (Erased.request a R K) (bill α β d μ N R G) := by
  have u := Paid.input (F:=F) (a:=input a K R G) (T:=bill α β d μ N R G)
  have z := u.snd.seq (paid_selectGate F d R G
    (budget a α β s v) (fun i => (v i).covers s.pos _))
  have y : Paid F (input a K R G) (fun i => (a i).a.gate) (bill α β d μ N R G) :=
    z.congr (fun i => (v i).gate.symm)
  exact ((u.fst.fst.pair y).pair u.fst.snd).pair u.snd.fst

theorem decode (y : I → Port.Answer) :
    Paid F (Erased.decodeReq a α β y) (fun i => (a i).answer α β (y i)) (bill α β d μ N R G) :=
  (Erased.pay_decode a α β s.pos (fun i => (v i).bounds) y).grow 34
    (fun i => by simpa using (v i).thin s.pos (degree α β))

variable {j q : I → ℕ} {c : ℕ}
  (u : ∀ i, Restart.Short (warehouse (a i).a.d.x) (j i * Rounds.increment (q i)))
  (l : ∀ i, j i ≤ c*((a i).a.d.t.pairs+(a i).a.d.t.rows))
  (e : ∀ i, q i ≤ c*((a i).a.d.t.pairs+(a i).a.d.t.rows))
include u l e good

theorem display :
    Paced F (input a K R G) (result a α β R) (bill α β d μ N R G) (waits a α) := by
  have h := s.gt.le
  have t := Erased.display a α β s.pos (fun i => (v i).bounds) K good h u l e
  refine ((prepare a K α β s v).paced _).seq (t.grow 36 ?_)
  intro i
  have r := add_le_add (Guarded.wide s (v i) (Desk.degree α β)) ((v i).thin s.pos (degree α β))
  exact r.trans_eq (by unfold bill;norm_num;ring)

end BandCost.Bare
end NR15.Tier.Market


