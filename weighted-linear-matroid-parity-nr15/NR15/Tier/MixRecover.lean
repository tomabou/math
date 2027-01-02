import NR15.Tier.MixOutput
/-! The same linear rectangular envelope suffices to decode the
chosen labels and the surviving singletons. -/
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
namespace Mixer
variable {I : Type*} (a : I → Hybrid F)
  (α : Passes F σ) (β : SignedTerminal.Solver α) {N R : I → ℕ}
  {θ : I → ℝ} {δ : ℝ}
  (p : 0 < δ) (v : ∀ i, (a i).Bounds (N i) (R i) (θ i))
include p v


abbrev Reader (F : Type) := ((Request F × Gallery F) × Port.Answer) × Mem ℕ
abbrev decodeReq (y : I → Port.Answer) (i : I) :=
  ((base a i,maps a α β i),y i)
abbrev readReq (y : I → Port.Answer) (i : I) : Reader F :=
  (decodeReq a α β y i,Gallery.roots (maps a α β i))

def checkAt (z : Reader F) (j k : ℕ) :=
  let e := z.1.1.2
  let r := z.1.2.2.1 (z.2 (Market.mark (Vault.b (Blend.vault e.1)) j))
  let L := if r = 0 then ((0,fun _ => 0):Ids) else Blend.labels e.1 (Gallery.src e (r-1))
  decide (k < L.1) && decide (L.2 k = j)

variable (y : I → Port.Answer)

theorem pay_mask : Paid F (decodeReq a α β y)
    (fun i => Gallery.mask (maps a α β i) (y i) (a i).a.d.t.pairs) (bill N R θ δ) := by
  have q := budget a p v
  have u := Paid.input (F:=F) (a:=decodeReq a α β y) (T:=bill N R θ δ)
  have k := u.pair (u.fst.snd.seq (pay_roots a α β p v))
  apply k.seq
  apply Fixed.flags (show Fixed F (fun x : Reader F => x.1.1.1.1.pairs) by circuit)
    (show Fixed F (fun x : Reader F => 2*Gallery.height x.1.1.2+2) by circuit)
    (show Fixed F (fun x : (Reader F × ℕ) × ℕ => checkAt x.1.1 x.1.2 x.2) by circuit)
    (readReq a α β y) q
  intro i
  change ((a i).a.d.t.pairs:ℝ)*((↑(2*Digit.height (a i).a.d.x+2:ℕ):ℝ)+1) ≤ _
  rw [mul_comm,← Nat.cast_add_one]
  exact ((v i).area p (v i).list (v i).pairs).2.2

theorem pay_decode : Paid F (decodeReq a α β y) (fun i => (a i).answer α β (y i))
    (bill N R θ δ) := by
  have q := budget a p v
  have u := Paid.input (F:=F) (a:=decodeReq a α β y) (T:=bill N R θ δ)
  have t := Fixed.payTab (show Fixed F (Gallery.width (F:=F)) by circuit) (.num 0)
    (show Fixed F (fun z : Gallery F × ℕ => Tape.loc z.1.2 z.2) by circuit)
    (maps a α β) q (fun i => (v i).enough p (v i).width)
  have s := u.fst.snd.seq t
  have g := u.fst.fst.snd
  have m := u.fst.fst.fst.fst.fst.pair
    (g.fst.fst.snd.pair (g.fst.snd.snd.fst.fst.snd.pair s))
  exact (m.pair (u.snd.pair (pay_mask a α β p v y))).seq
    (Port.paid _ q (fun i => (v i).enough p (v i).count))

end Mixer
end NR15.Tier.Market
