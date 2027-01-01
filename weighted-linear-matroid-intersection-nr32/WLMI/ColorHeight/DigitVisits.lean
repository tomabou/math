import WLMI.ColorHeight.DigitFar
import WLMI.ThreadBits.Result

/-! # Concrete compiler calls on the original recursively generated dictionaries

The postprocessing estimates require only the preceding digit executions,
on the same tape. In particular, no smallness condition is imposed on a
price or a result computed by a digit solver.
-/
noncomputable section
namespace WLMI.ThreadBits.Digits
open History Height Height.Flow Model LV
open Twin (tree Link)
variable {K X Y : Type} [Field K] [DecidableEq K] {C : Machine K}
    {k q w n r l b fee err i j d : ℕ} {O : Origin K l r}
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem trace {I : Link X X} {J : Link Y Y} {p : Jet K X Y}
    (hp : Twin.Joint C.link I J p p) (x : X) :
    JTrace C k p (I.repr x) ↔ ∀ u, Good C k I p x u := by
  obtain ⟨W,hW,_⟩ := hp
  constructor
  · intro h u
    obtain ⟨e,he⟩ := hW.loader ℚ
    unfold Good
    rw [encode_repr hW,← he u]
    exact h (e u)
  · intro h ξ
    obtain ⟨u,hu⟩ := encode_loaded hW ξ
    rw [hu]
    exact h u

/-- A local budget for the price readout in terms of the preceding subroutine. -/
structure Ready (C : Machine K) (k q w b : ℕ) (I : Link X X) (p : Jet K X Y) (x : X) : Prop where
  check : JTrace C k p (I.repr x)
  time : ∀ u, cost q w (p.run x u).2 ≤ b

theorem dense_rank (M : MM.Shapes) (S : MM.Square) (R : Flag.Policy) (hn : 0 < n)
    (i l : ℕ) (hb : n+n ≤ 2^d) :
    Ranked d (Flag.digits (K:=K) M S R hn i l) := by
  intro x u
  unfold Flag.digits
  erw [Flow.input]
  unfold Flag.digitSplit
  erw [Flow.post,Flow.carry]
  exact Ranks.publish _ _ _ hb

theorem warm_rank (E : Copanel.Engine K n r l fee err) (i j : ℕ) (hb : n+n ≤ 2^d) :
    Ranked d (Copanel.publish E (Copanel.giveCode j) i) := by
  intro x u
  unfold Copanel.publish
  erw [Flow.post,Flow.carry]
  exact Ranks.give _ _ _ hb

theorem far_rank (E : Far.Refiner K n r l fee err) (i j : ℕ) (hb : n+n ≤ 2^d) :
    Ranked d (Far.publish E i j) := by
  intro x u
  unfold Far.publish
  erw [Flow.post,Flow.carry]
  exact Ranks.give _ _ _ hb

theorem dense (L : Laws C) (B : Pull C) (D : Ledger C k q w)
    (M : MM.Shapes) (S : MM.Square) (R : Flag.Policy) (hn : 0 < n)
    (i : ℕ) (hk : k ≤ b) (hi : i ≤ b) (hj : R.margin ≤ b) (hd : n+n ≤ 2^d)
    (h : ∀ x : Flag.Message K n l, O.dIn x →
      Ready C k q w b (signed C n (n+n)) (Flag.leadingJet M S hn i l)
        (Flag.send i (x.2.1,x.2.2.1,x.2.2.2.2))) :
    SolvedDense C O b d (Flag.digits M S R hn i l) := by
  refine ⟨?_,dense_rank M S R hn i l hd⟩
  intro x hx
  apply JTrace.inputValue (Model.Build.atom .snd) (y:=(ask C n).repr x.2)
  · exact ⟨C.free rfl,C.out_snd _⟩
  · apply (trace (Twin.Proofs.WLMI.Flag.digitSplit C.link M S hn i l R.margin) x.2).mpr
    intro u
    have he := h x hx
    exact split L B D M S hn i l _ _ u hk hi hj
      ((trace (leading L B D M S hn i l).paired _).mp he.check u) (he.time u)

theorem warm_solved (L : Laws C) (B : Pull C) (D : Ledger C k q w)
    (E : Copanel.Engine K n r l fee err) (eE : Twin.Records.WLMI.Copanel.Engine C.link E E)
    (i j : ℕ) (hk : k ≤ b) (hi : i ≤ b) (hj : j ≤ b) (hd : n+n ≤ 2^d)
    (h : ∀ x : Skin.Message K n r l, O.wIn x →
      Ready C k q w b (opening C n r) (Copanel.digits E i)
        (x.2.1,(2:ℝ)^i*x.2.2.2.2,Flag.colored x.2.2.1)) :
    SolvedWide C O b d (Copanel.publish E (Copanel.giveCode j) i) := by
  refine ⟨?_,warm_rank E i j hd⟩
  intro x hx
  have hE := (warm_digits L B D E eE i).paired
  have he := h x hx
  intro ξ
  obtain ⟨u,hu⟩ := encode_loaded hE.tape ξ
  change C.safe b _ (.prod _ ((Twin.draw (Copanel.digits E i).tape).load ξ))
  rw [hu]
  exact warm_publish L B D E eE i j x u hk hi hj ((trace hE _).mp he.check u) (he.time u)

theorem far_solved (L : Laws C) (B : Pull C) (D : Ledger C k q w)
    (E : Far.Refiner K n r l fee err) (eE : Twin.Records.WLMI.Far.Refiner C.link E E)
    (i j : ℕ) (hk : k ≤ b) (hi : i ≤ b) (hj : j ≤ b) (hd : n+n ≤ 2^d)
    (h : ∀ x : Skin.Message K n r l, O.wIn x →
      Ready C k q w b (far_opening C n r l) (Far.digits E i)
        (x.1,x.2.1,(2:ℝ)^i*x.2.2.2.2,Flag.colored x.2.2.1)) :
    SolvedWide C O b d (Far.publish E i j) := by
  refine ⟨?_,far_rank E i j hd⟩
  intro x hx
  have hE := (far_digits L B D E eE i).paired
  have he := h x hx
  intro ξ
  obtain ⟨u,hu⟩ := encode_loaded hE.tape ξ
  change C.safe b _ (.prod _ ((Twin.draw (Far.digits E i).tape).load ξ))
  rw [hu]
  exact far_publish L B D E eE i j x u hk hi hj ((trace hE _).mp he.check u) (he.time u)

end WLMI.ThreadBits.Digits
