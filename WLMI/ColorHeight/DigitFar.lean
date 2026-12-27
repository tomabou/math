import WLMI.ColorHeight.DigitWarm

/-! # Price publication in the sparse long-range solver

The alphabet and both thin factors are carried as field data. No price
information is required from them.  Each estimate uses only a check of
the actual preceding run on its given tape.
-/
noncomputable section
namespace WLMI.ThreadBits.Digits
open History BodyHeight Model LV
open Twin (tree vec same Link)
open WeightBits (Ext)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {k q w n r l b fee err : ℕ} {s : WeightBits.State q}

set_option maxHeartbeats 900000
set_option maxRecDepth 8192

abbrev alpha (C : Machine K) (l : ℕ) := vec (Fin l) C.link
abbrev far_request (C : Machine K) (n r l : ℕ) := Twin.pair (alpha C l) (warm C n r)
abbrev far_query (C : Machine K) (n r l : ℕ) := Twin.pair (alpha C l) (query C n r)
abbrev far_answer (C : Machine K) (n r l : ℕ) := Twin.pair (alpha C l) (answer C n r)
abbrev far_opening (C : Machine K) (n r l : ℕ) := Twin.pair (alpha C l) (opening C n r)

theorem far_one (P : Pull C) (D : Ledger C k q w)
    (E : Far.Refiner K n r l fee err) (eE : Twin.Records.WLMI.Far.Refiner C.link E E) :
    JetBound C k q w (far_query C n r l) (far_answer C n r l)
      (fun s x => Query s x.2) (fun s x => Answer s x.2) (Far.one E) := by
  let c := Far.keep (l:=l) (Copanel.queryCode (K:=K) (n:=n) (r:=r))
  have hc := Twin.Proofs.WLMI.Far.keep (l:=l) C.link (query C n r) (warm C n r)
    _ _ (Twin.Proofs.WLMI.Copanel.queryCode C.link)
  have hd : JetBound C k q w (far_query C n r l) (header n)
      (fun s x => Query s x.2) (fun s y => Rows s (Portal.Header.y y)) (E.jet.input c) := by
    obtain ⟨hE,_⟩ := eE
    refine ⟨Twin.Proofs.WLMI.LV.Jet.input C.link _ _ _ E.jet E.jet hE c c hc,?_⟩
    intro s x u hx ok
    have ht := JetBound.subinput (d:=E.jet) P c hc x u ok
    have hr : RealLeaves s.den s.bound ((far_request C n r l).repr
        (x.1,x.2.1,x.2.2.2.1,x.2.2.2.2.1)) :=
      .prod (.array fun i => D.scalar (x.1 i)) (warm_input D hx)
    obtain ⟨t,he,hy⟩ := JetBound.checked (s:=s) D hE _ u hr ht
    erw [Jet.input_run c E.jet x u]
    simp only [addCost]
    refine ⟨t,he.more ?_,header_price hy⟩
    apply Nat.mul_le_mul_left
    exact Nat.le_add_left _ _
  exact JetBound.post P hd Far.distribute (Twin.Proofs.WLMI.Far.one C.link E E eE)
    (fun _ _ _ x y h hx hy => ⟨hx.rounded.move h,hy⟩)

theorem far_digits (L : Laws C) (P : Pull C) (D : Ledger C k q w)
    (E : Far.Refiner K n r l fee err) (eE : Twin.Records.WLMI.Far.Refiner C.link E E) (j : ℕ) :
    JetBound C k q w (far_opening C n r l) (far_answer C n r l)
      (fun _ _ => True) (fun s x => Answer s x.2) (Far.digits E j) := by
  have hd := far_one P D E eE
  induction j with
  | zero =>
    exact JetBound.input P D (Far.keep Copanel.initialCode)
      (Twin.Proofs.WLMI.Far.keep C.link (opening C n r) (query C n r)
        _ _ (Twin.Proofs.WLMI.Copanel.initialCode C.link))
      (fun s _ _ => ⟨s,(Ext.refl s).more (by decide),Rows.zero,Rows.zero⟩) hd
  | succ j ih =>
    exact JetBound.link L P ih (JetBound.input P D (Far.keep (Copanel.furtherCode E.pos))
      (Twin.Proofs.WLMI.Far.keep C.link (answer C n r) (query C n r)
        _ _ (Twin.Proofs.WLMI.Copanel.furtherCode C.link E.pos))
      (fun s _ hx => ⟨_,advance s,next E.pos hx⟩) hd)

theorem far_publish (L : Laws C) (P : Pull C) (D : Ledger C k q w)
    (E : Far.Refiner K n r l fee err) (eE : Twin.Records.WLMI.Far.Refiner C.link E E)
    (i j : ℕ) (x : Skin.Message K n r l) (u : (Far.digits E i).Space)
    (hk : k ≤ b) (hi : i ≤ b) (hj : j ≤ b)
    (ok : Good C k (far_opening C n r l) (Far.digits E i)
      (x.1,x.2.1,(2:ℝ)^i*x.2.2.2.2,Flag.colored x.2.2.1) u)
    (ht : cost q w ((Far.digits E i).run
      (x.1,x.2.1,(2:ℝ)^i*x.2.2.2.2,Flag.colored x.2.2.1) u).2 ≤ b) :
    Good C b (message C n r l) (Far.publish E i j) x u := by
  apply JetBound.publication L (Far.feedCode i) (Twin.Proofs.WLMI.Far.feedCode C.link i)
    (Far.payout E.pos j) (far_digits L P D E eE i) x u trivial hk (L.far_feed i hi) ok
  intro s hs hz
  exact L.far_payout E.pos j hj (ledger_price hs hz.price ht)

end WLMI.ThreadBits.Digits
