import NR15.Flag.SummitRate

/-! Discharge the static alphabetic flag premise of the signed
terminal solver using the saturated transfer program. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Summit
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
open NR15.Digit NR15.Tier.Study NR53.Phase
variable {F : Type} [Field F] [DecidableEq F]
  {ι : Type*} {T : ι → ℝ} {M : Fold.Panel F}
  {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
  {δ : ℝ} (pos : 0 < δ) {σ : ℝ} {t : NR15.Digit.Stage F} {x : Digit.Frame F} {a : Mem F}


include ok
theorem pay (h : 3/2 ≤ σ)
    (s : ι → NR15.Digit.Stage F) (x : ι → Digit.Frame F) (a : ι → Mem F)
    (Z : ι → Fold.Panel F) (w : ∀ i, Study.Record.Fed (s i) (x i) (a i) (Z i)) :
    ∃ (o : ι → Study.Record.Sheet F) (k : ℕ),
      Paid F Z o (fun i => (s i).bill σ k) ∧
      ∀ i, Study.Record.Issued (s i) (x i) (a i) (o i) := by
  choose o v p q g using fun i => issued ok (by norm_num : (0:ℝ)<1/4) (w i)
  obtain ⟨C,k,m⟩ := global_rate (F:=F) h
  have b := (bill (by norm_num : (0:ℝ)<1/4) J).paid p
  have d : Budget v := fun i => by obtain ⟨_,_,a,_⟩ := p i; exact a.1
  have t : Fixed F (fun x : Fold.Panel F => prepare x) := by circuit
  refine ⟨o,k,((t.paid Z d).seq b).grow C ?_,q⟩
  intro i
  obtain ⟨n,r,l,e⟩ := g i
  exact e.trans_le (m _ _ _ r l)

theorem terminal {s : Passes F σ} (u : Study.Record s) (p : 3/2 < σ) :
    Nonempty (SignedTerminal.Solver s) := by
  refine u.via p ok ?_
  intro Z w
  exact pay ok p.le (Study.Record.node s) u.rotated u.query Z w

end NR15.Flag.Ordered.Bottom.Pass.Summit
