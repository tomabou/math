import WLMI.ColorHeight.EnvelopeWork

/-! # Complete payment of both compact digit solvers -/
noncomputable section
namespace WLMI.ThreadBits.Digits.Allowance
open WLMI.Height WLMI.Flag WLMI.Flag.Tiers WLMI.Skin
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {i j k q w r L : ℕ} {O : Origin K (samples L) r} {F : Sharp} {Z : Spine.Supply}
    {M : MM.Shapes} {S : MM.Square} (P : Allowance C O F Z M S i j k q w)

include P

theorem denseDigits {n : ℕ} (hn : 0 < n) (he : n ≤ i) {d : ℕ} :
    SolvedDense C O j i (Flag.digits M S (policy L d) hn (Tiers.digits L) (samples L)) := by
  let x := P.atSize hn hn le_rfl he
  obtain ⟨hs,hp⟩ := max_le_iff.mp (max_le_iff.mp (P.ops x rfl)).1
  have ht := (cost_mono (q:=q) (w:=w) (le_max_left _ _)).trans (P.times x rfl)
  exact Normal.dense P.machines.laws P.machines.pull P.ledger P.roots M S (policy L d) hn _
    (rapidReady P.machines.laws P.machines.pair M hn _ hp)
    hs P.hk P.digitLength (P.margin d) (capacity he) ht

theorem warmDigits {n u d : ℕ} (e : Skin.Local.Size n r u L) (he : n ≤ i) (hd : d ≤ 6) :
    SolvedWide C O j i ((Skin.Local.digit_large F Z M S e hd).program (Twin.world K)) := by
  let x := P.atSize e.length e.pos e.big he
  obtain ⟨hf,h⟩ := max_le_iff.mp (max_le_iff.mp (P.ops x rfl)).2
  have hs := (max_le_iff.mp h).1
  have ht := (cost_mono (q:=q) (w:=w)
    ((le_max_left _ _).trans (le_max_right _ _))).trans (P.times x rfl)
  exact Warm.large P.machines.laws P.machines.pull P.ledger P.roots F Z M S e hd
    (spineReady P.machines.laws P.machines.pair Z e hs)
    hf le_rfl P.hk P.digitLength (P.margin d) (capacity he) ht

theorem near : NearTerms C O F Z M S j i := by
  obtain ⟨hi,h⟩ := max_le_iff.mp P.basics
  obtain ⟨hf,h⟩ := max_le_iff.mp (max_le_iff.mp h).2
  obtain ⟨hd,hw⟩ := max_le_iff.mp (max_le_iff.mp h).2
  have hz : ∀ {n}, n ≤ i → n ≤ 578*i := by intros; omega
  refine ⟨⟨P.machines.laws,P.roots,P.stride,?_,?_,
    Fitting.fitters P.machines.laws P.machines.fit P.length hf,?_⟩,hi,?_,?_,?_⟩
  · exact fun n hn => (Transfer.dense_fee_le P.roots (hz hn)).trans hd
  · exact fun n hn => (Transfer.dense_le P.roots (hz hn)).trans hd
  · exact fun hn he _ _ _ => P.denseDigits hn he
  · exact fun n hn => (Transfer.product_le P.roots (hz hn)).trans hd
  · exact fun n hn => (Transfer.wide_le P.roots (hz hn)).trans hw
  · exact fun e he _ hd => P.warmDigits e he hd

end WLMI.ThreadBits.Digits.Allowance
