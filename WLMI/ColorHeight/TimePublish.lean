import WLMI.ColorHeight.TimeDigits

/-! # The publication theorem with a bound on real prices only -/
noncomputable section
namespace WLMI.ThreadBits.Digits.RealTime
open History Model LV Height Height.Flow BodyHeight
open Twin (Link tree)
open WeightBits (Ext)
variable {K : Type} [Field K] [DecidableEq K]
    {k q w n r l fee err t b d : ℕ} {C : Machine K} {O : Origin K l r}
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

variable (E : Far.Refiner K n r l fee err) (eE : Twin.Records.WLMI.Far.Refiner C.link E E)

theorem traced_one (x : Far.Ask K n r l)
    (h : ∀ y z, JTrace C k E.jet ((far_request C n r l).repr (x.1,x.2.1,y,z))) :
    JTrace C k (Far.one E) ((far_query C n r l).repr x) := by
  have hh := JTrace.input (Far.keep Copanel.queryCode) x
    (Twin.Proofs.WLMI.Far.keep C.link (query C n r) (warm C n r) _ _
      (Twin.Proofs.WLMI.Copanel.queryCode C.link))
    (C.free rfl) (h _ _)
  intro ξ
  exact C.seq (hh.carry ξ) (C.free rfl)

include eE in
theorem traced (L : Laws C) (P : Pull C) (D : Ledger C k q w)
    (j : ℕ) (x : Far.Start K n r l)
    (h : ∀ y z, JTrace C k E.jet ((far_request C n r l).repr (x.1,x.2.1,y,z))) :
    JTrace C k (Far.digits E j) ((far_opening C n r l).repr x) := by
  induction j with
  | zero =>
    exact JTrace.input (Far.keep Copanel.initialCode) x
      (Twin.Proofs.WLMI.Far.keep C.link (opening C n r) (query C n r) _ _
        (Twin.Proofs.WLMI.Copanel.initialCode C.link))
      (C.free rfl) (traced_one E _ h)
  | succ j ih =>
    apply JTrace.link L (far_digits L P D E eE j).paired ih
    intro u
    apply JTrace.input (Far.keep (Copanel.furtherCode E.pos)) _
      (Twin.Proofs.WLMI.Far.keep C.link (answer C n r) (query C n r) _ _
        (Twin.Proofs.WLMI.Copanel.furtherCode C.link E.pos))
      (C.free (keep _ (further E.pos)))
    apply traced_one
    dsimp only
    erw [(far_packet E j x u).1,(far_packet E j x u).2]
    exact h

include eE in
theorem publish (L : Laws C) (P : Pull C) (D : Ledger C k q w)
    (i j : ℕ) (hk : k ≤ b) (hi : i ≤ b) (hj : j ≤ b) (hd : n+n ≤ 2^d)
    (ht : cost q w (priceBill t i) ≤ b)
    (hr : Retains C k q w t E.jet)
    (h : ∀ A : Skin.Pack K n r, O.wide A → ∀ y z,
      JTrace C k E.jet ((far_request C n r l).repr (O.s,A,y,z))) :
    SolvedWide C O b d (Far.publish E i j) := by
  refine ⟨?_,far_rank E i j hd⟩
  intro x hx
  have hE := (far_digits L P D E eE i).paired
  let z : Far.Start K n r l := (x.1,x.2.1,(2:ℝ)^i*x.2.2.2.2,Flag.colored x.2.2.1)
  have he : JTrace C k (Far.digits E i) ((far_opening C n r l).repr z) := by
    apply traced E eE L P D
    unfold z
    rw [hx.1]
    exact h x.2.1 hx.2
  intro ξ
  obtain ⟨u,hu⟩ := encode_loaded hE.tape ξ
  change C.safe b _ (.prod _ ((Twin.draw (Far.digits E i).tape).load ξ))
  rw [hu]
  have ok := (trace hE z).mp he u
  obtain ⟨s,hs,hz⟩ := Keep.series E eE L P D hr i (Digits.start q) z u trivial ok
  apply JetBound.publication L (Far.feedCode i) (Twin.Proofs.WLMI.Far.feedCode C.link i)
    (Far.payout E.pos j) (far_digits L P D E eE i) x u trivial hk (L.far_feed i hi) ok
  intro _ _ _
  exact L.far_payout E.pos j hj (ledger_price hs hz.price ht)

end WLMI.ThreadBits.Digits.RealTime
