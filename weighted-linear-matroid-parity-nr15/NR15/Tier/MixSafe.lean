import NR15.Tier.MixWrap
import NR15.Boot.Gate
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
namespace BandCost.Guarded
open NR15.Cost
section
variable {d N R G : ℕ} {μ : ℝ} (safe : Boot.Safe d σ μ)
include safe
theorem narrow {r n t : ℕ} (k : ℕ) (h : 1 < R) (p : 0 < G)
    (u : r ≤ R) (l : n+r ≤ N) (f : t = selectGate d R G) :
    Narrow.tariff σ k r n t ≤ 2*fee d μ k N R G := by
  have e := safe.rate (v:=(t:ℝ)) (g:=G) (Nat.zero_lt_of_lt h) (by positivity) (by rw [f]) safe.slack.le
  have z : (t:ℝ)^σ + r ≤ 2*rootRate d μ R G := by
    rw [two_mul]
    exact add_le_add e ((Nat.cast_le.mpr u).trans (base h p safe.pos d))
  unfold Narrow.tariff fee
  have t : (n:ℝ) ≤ N := Nat.cast_le.mpr ((Nat.le_add_right n r).trans l)
  have a : (logFactor (n+r):ℝ) ≤ logFactor N := Nat.cast_le.mpr (logFactor_mono l)
  refine (mul_le_mul (mul_le_mul z t (by positivity)
    (mul_nonneg (by norm_num) (rootRate_nonneg _ _ _ _)))
    (pow_le_pow_left₀ (by positivity) a _) (by positivity)
    (mul_nonneg (mul_nonneg (by norm_num) (rootRate_nonneg _ _ _ _)) (by positivity))).trans ?_
  exact le_of_eq (by ring)

theorem wide {b : Hybrid F} (v : Limits b d N R G) (k : ℕ) :
    Narrow.tariff σ k b.a.d.t.x.rows b.a.d.t.x.pairs b.a.gate ≤
      2*fee d μ k N R G :=
  narrow safe k v.scale v.low (by have := v.stage;omega) v.extent v.gate

end

variable {I : Type*} (a : I → Hybrid F) {d : ℕ} {μ : ℝ}
  (α : Passes F σ) (β : SignedTerminal.Solver α)
  {N R G : I → ℕ} (s : Boot.Safe d σ μ)
  (v : ∀ i, Limits (a i) d (N i) (R i) (G i))


abbrev bill (d : ℕ) (μ : ℝ) (N R G : I → ℕ) (i : I) := fee d μ (Desk.degree α β) (N i) (R i) (G i)
abbrev input (R G : I → ℕ) (i : I) := ((Mixer.base a i,(a i).w),R i,G i)
abbrev result (R : I → ℕ) (i : I) := (Mixer.maps a α β i,Mixer.output a α β R i)
abbrev waits (i : I) := (a i).a.d.t.limit α.delay

theorem degree : 1 ≤ Desk.degree α β := by unfold Desk.degree;omega

include s v

theorem budget : Budget (bill α β d μ N R G) := fun i => (v i).budget s.pos _

theorem prepare : Paid F (input a R G) (Mixer.request a R) (bill α β d μ N R G) := by
  have u := Paid.input (F:=F) (a:=input a R G) (T:=bill α β d μ N R G)
  have z := u.snd.seq (paid_selectGate F d R G
    (budget a α β s v) (fun i => (v i).covers s.pos _))
  have y : Paid F (input a R G) (fun i => (a i).a.gate) (bill α β d μ N R G) :=
    z.congr (fun i => (v i).gate.symm)
  exact ((u.fst.fst.pair y).pair u.fst.snd).pair u.snd.fst

theorem decode (y : I → Port.Answer) :
    Paid F (Mixer.decodeReq a α β y) (fun i => (a i).answer α β (y i)) (bill α β d μ N R G) :=
  (Mixer.pay_decode a α β s.pos (fun i => (v i).bounds) y).grow 34
    (fun i => by simpa using (v i).thin s.pos (degree α β))

variable {j q : I → ℕ} {c : ℕ}
  (u : ∀ i, Restart.Short (warehouse (a i).a.d.x) (j i * Rounds.increment (q i)))
  (l : ∀ i, j i ≤ c*((a i).a.d.t.pairs+(a i).a.d.t.rows))
  (e : ∀ i, q i ≤ c*((a i).a.d.t.pairs+(a i).a.d.t.rows))
include u l e

theorem display :
    Paced F (input a R G) (result a α β R) (bill α β d μ N R G) (waits a α) := by
  have h := s.gt.le
  have t := Mixer.display a α β s.pos (fun i => (v i).bounds) h u l e
  refine ((prepare a α β s v).paced _).seq (t.grow 36 ?_)
  intro i
  have r := add_le_add (wide s (v i) (Desk.degree α β)) ((v i).thin s.pos (degree α β))
  exact r.trans_eq (by unfold bill;norm_num;ring)

end BandCost.Guarded
end NR15.Tier.Market

