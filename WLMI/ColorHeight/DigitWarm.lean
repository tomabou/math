import WLMI.ColorHeight.DigitLeading
import WLMI.ColorHeight.FarReadout

/-! # The warm-start digit solver

The current price is obtained by selecting entries of a header. In
particular, taking this price preserves a common denominator, even when the
labels contain repetitions or empty slots and the solver is unsuccessful.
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

abbrev packet (C : Machine K) (n r : ℕ) :=
  Twin.pair (table C n r) (Twin.pair (table C r n) (vec (Fin n) C.link))
abbrev warm (C : Machine K) (n r : ℕ) :=
  Twin.pair (packet C n r) (Twin.pair (grid n) (grid (n+n)))
abbrev query (C : Machine K) (n r : ℕ) :=
  Twin.pair (packet C n r) (Twin.pair (same (A:=ℝ)) (Twin.pair (grid n) (prices (n+n))))
abbrev opening (C : Machine K) (n r : ℕ) :=
  Twin.pair (packet C n r) (Twin.pair (same (A:=ℝ)) (grid (n+n)))
abbrev message (C : Machine K) (n r l : ℕ) :=
  Twin.pair (vec (Fin l) C.link) (Twin.pair (packet C n r)
    (Twin.pair (grid n) (Twin.pair (colors n) (same (A:=ℝ)))))
abbrev header (n : ℕ) := Twin.pair (Twin.pair (labels n (n+n)) (labels n (n+n)))
  (Twin.pair (prices n) (Twin.pair
    (Twin.pair (natural n) (Twin.pair (natural n) (natural (n+n)))) (grid (n+n))))
abbrev answer (C : Machine K) (n r : ℕ) := Twin.pair (query C n r) (header n)

structure Query (s : WeightBits.State q) (x : Copanel.Query K n r) : Prop where
  row : Rows s x.2.2.1
  rounded : Rows s x.2.2.2.1

structure Answer (s : WeightBits.State q) (x : Copanel.State K n r) : Prop where
  rounded : Rows s x.1.2.2.2.1
  price : Rows s x.2.y

theorem next (hn : 0 < n) {x : Copanel.State K n r} (hx : Answer s x) :
    Query (bump s 4)
      ((x.1.1,x.1.2.1,Copanel.headerPrice K hn x.2,Layer.newWeights x.1.2.1 x.1.2.2.2) :
        Copanel.Query K n r) := by
  refine ⟨?_,(hx.rounded.leading x.1.2.1).more 2⟩
  intro i
  exact hx.price.more 4 _

theorem warm_input (D : Ledger C k q w) {x : Copanel.Query K n r} (hx : Query s x) :
    RealLeaves s.den s.bound ((warm C n r).repr (x.1,x.2.2.1,x.2.2.2.1)) :=
  .prod (.prod (table_leaves (s:=s) D x.1.1) (.prod (table_leaves (s:=s) D x.1.2.1)
    (.array fun i => D.scalar (x.1.2.2 i)))) (.prod hx.row.array hx.rounded.array)

theorem header_price {v : Portal.Header n} (h : RealLeaves s.den s.bound ((header n).repr v)) :
    Rows s v.y := Rows.ofArray (Args.snd h).fst.snd

theorem warm_one (P : Pull C) (D : Ledger C k q w)
    (E : Copanel.Engine K n r l fee err) (eE : Twin.Records.WLMI.Copanel.Engine C.link E E) :
    JetBound C k q w (query C n r) (answer C n r) Query Answer
      (Copanel.oneDigit E) := by
  refine ⟨Twin.Proofs.WLMI.Copanel.oneDigit C.link E E eE,?_⟩
  intro s x u hx ok
  have ht := JetBound.subinput (d:=E.jet) P Copanel.queryCode
    (Twin.Proofs.WLMI.Copanel.queryCode C.link) x u (P.pair ok).2
  obtain ⟨hE,_⟩ := eE
  obtain ⟨t,he,hy⟩ := JetBound.checked (s:=s) D hE _ u (warm_input D hx) ht
  unfold Copanel.oneDigit
  erw [Jet.carry_run (E.jet.input Copanel.queryCode) x u,Jet.input_run Copanel.queryCode E.jet x u]
  simp only [addCost]
  refine ⟨t,he.more ?_,hx.rounded.move he,header_price hy⟩
  apply Nat.mul_le_mul_left
  exact le_trans (Nat.le_add_left _ _) ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

theorem warm_digits (L : Laws C) (P : Pull C) (D : Ledger C k q w)
    (E : Copanel.Engine K n r l fee err) (eE : Twin.Records.WLMI.Copanel.Engine C.link E E) (j : ℕ) :
    JetBound C k q w (opening C n r) (answer C n r) (fun _ _ => True) Answer
      (Copanel.digits E j) := by
  have hd := warm_one P D E eE
  induction j with
  | zero =>
    exact JetBound.input P D Copanel.initialCode (Twin.Proofs.WLMI.Copanel.initialCode C.link)
      (fun s _ _ => ⟨s,(Ext.refl s).more (by decide),Rows.zero,Rows.zero⟩) hd
  | succ j ih =>
    exact JetBound.link L P ih (JetBound.input P D (Copanel.furtherCode E.pos)
      (Twin.Proofs.WLMI.Copanel.furtherCode C.link E.pos)
      (fun s _ hx => ⟨_,advance s,next E.pos hx⟩) hd)

theorem warm_publish (L : Laws C) (P : Pull C) (D : Ledger C k q w)
    (E : Copanel.Engine K n r l fee err) (eE : Twin.Records.WLMI.Copanel.Engine C.link E E)
    (i j : ℕ) (x : Skin.Message K n r l) (u : (Copanel.digits E i).Space)
    (hk : k ≤ b) (hi : i ≤ b) (hj : j ≤ b)
    (ok : Good C k (opening C n r) (Copanel.digits E i)
      (x.2.1,(2:ℝ)^i*x.2.2.2.2,Flag.colored x.2.2.1) u)
    (ht : cost q w ((Copanel.digits E i).run
      (x.2.1,(2:ℝ)^i*x.2.2.2.2,Flag.colored x.2.2.1) u).2 ≤ b) :
    Good C b (message C n r l) (Copanel.publish E (Copanel.giveCode j) i) x u := by
  apply JetBound.publication L (Copanel.feedCode i) (Twin.Proofs.WLMI.Copanel.feedCode C.link i)
    (Copanel.giveCode j) (warm_digits L P D E eE i) x u trivial hk (L.feed i hi) ok
  intro s hs hz
  exact L.give j hj (ledger_price hs hz.price ht)

end WLMI.ThreadBits.Digits
