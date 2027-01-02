import NR15.Flag.QuayMask

/-! From a single saturated transfer program and a prepared
physical desk, obtain the complete mixed response instance. -/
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


def call (M : Fold.Panel F) : Input F :=
  ((M,d.n,dark d,d.t.pairs),flags (counter d gate M))

def Agrees (b : Market.Hybrid F) :=
  b.a.d.t = d.t ∧ b.a.d.x = d.x ∧ b.a.gate = gate

include ok
theorem converted (pos : 0 < δ) (p : panel d (M:=M)) :
    ∃ b : Market.Hybrid F, Agrees d gate b ∧
      Proves J δ (call d gate M) b.w (Summit.work δ d.n (dark d) d.t.pairs) := by
  obtain ⟨Q,g⟩ := register d.q d.c
  have h := safe_root d.q d.c d.opened.unique g
  obtain ⟨w,c,u,θ,v,e,m⟩ := offered p ok pos d.c.stack g h (flagged d gate p)
    (large_private d)
  exact ⟨d.combine gate g e m (fun _ => Iff.rfl),⟨rfl,rfl,rfl⟩,c⟩

end NR15.Flag.Ordered.Bottom.Pass.Harbor
