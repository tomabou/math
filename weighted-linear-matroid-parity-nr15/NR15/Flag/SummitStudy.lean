import NR15.Flag.SummitOffer
import NR15.Tier.StudyTerminal

/-! Specialize the physical algorithm to the signed terminal.
Both counts are read directly from the panel. With no exposed
singletons, one half of its width is the number of pairs. -/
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


def prepare (M : Fold.Panel F) : Course.Task F :=
  (M,Level.width (Fold.Panel.cabinet M),Level.count (Fold.Panel.cabinet M),
    Level.width (Fold.Panel.cabinet M)/2)

theorem lengths {b : Witness t x} (h : Fold.Panel.Ready M (arrival t x a) b.τ (Witness.tag t)) :
    prepare M = (M,b.n,Level.count (arrival t x a),t.pairs) := by
  have u := Fintype.card_congr b.legs
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at u
  rw [prepare,h.same,Fold.thin_width,Fold.thin_count,h.sound.dim,show b.n/2 = t.pairs by omega]

include ok pos
theorem issued (h : Study.Record.Fed t x a M) :
    ∃ b v, Proves J δ (prepare M) b v ∧ Study.Record.Issued t x a b ∧
      ∃ n, n ≤ Study.span t ∧ Level.count (arrival t x a) ≤ Study.rank t ∧
      v = work δ n (Level.count (arrival t x a)) t.pairs := by
  obtain ⟨w,e,q,g⟩ := h
  have r := Profile.ofReady g (fun _ _ h => Sum.inl.inj h)
  obtain ⟨b,k,d,ι,v,s,l⟩ := offered r ok pos e.d.stack q e.safe
  refine ⟨b,_,(lengths g).symm ▸ k,⟨w,e,d,ι,v,q,s,l⟩,w.n,?_,?_,rfl⟩
  · exact (Crown.size v q).symm.trans_le (Study.Witness.Endpoint.counts v q).1
  have y : Level.count (arrival t x a) = Digit.height x :=
    congrArg Prod.snd (NR53.Branched.Window.final_dims (clock t x a))
  exact y.trans_le ((show Digit.height x ≤ 2*t.rows from w.cert.openFrame.rows).trans (by unfold Study.rank; omega))

end NR15.Flag.Ordered.Bottom.Pass.Summit
