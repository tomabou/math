import WLMI.ColorHeight.DigitJet
import WLMI.ColorHeight.DigitRapid

/-! # Projection of the real price slot across input and carry wrappers -/
noncomputable section
namespace WLMI.ThreadBits.Digits.JetBound
open History BodyHeight Model LV
open Twin (tree Link)
open WeightBits (Ext)
variable {K X Y Z : Type} [Field K] [DecidableEq K] {C : Machine K}
    {k q w a b : ℕ} {I : Link X X} {J : Link Y Y} {H : Link Z Z}
    {A : Inv q X} {B : Inv q Y} {F : Inv q Z}
    {p : Jet K X Y} {d : Jet K Y Z}

theorem post (P : Pull C) (hp : JetBound C k q w I J A B p)
    {f : X × Y → Z} (c : Build K f a)
    (hp' : Twin.Joint C.link I H (p.carry.applyB c) (p.carry.applyB c))
    (hf : ∀ s t m x y, Ext s m t → A s x → B t y → F t (f (x,y))) :
    JetBound C k q w I H A F (p.carry.applyB c) := by
  refine ⟨hp',?_⟩
  intro s x u hx ok
  have he : Good C k I p x u := (P.pair (P.seq ok).1).2
  obtain ⟨t,ht,hy⟩ := hp.bounded s x u hx he
  rw [Jet.applyB_run c p.carry x u,Jet.carry_run p x u]
  simp only [addCost,(c.spec _).1]
  refine ⟨t,ht.more ?_,hf _ _ _ x _ ht hx hy⟩
  apply Nat.mul_le_mul_left
  omega

/-- The only call requiring a separate execution estimate is the enclosed
digit solver. Its fee can be smaller than the price-output fee. -/
theorem publication (L : Laws C)
    {f : X → Y} (c : Build K f a)
    (hc : Twin.Program C.link I J c.program c.program)
    {Z' : Type} {g : X × Z → Z'} {a' : ℕ} (c' : Build K g a')
    (hd : JetBound C k q w J H B F d)
    (x : X) (u : d.Space) (hx : B (start q) (f x))
    (hb : k ≤ b)
    (hin : C.safe b (tree c.program) (I.repr x))
    (ok : Good C k J d (f x) u)
    (hout : ∀ s, Ext (start q) (w * (d.run (f x) u).2) s → F s (d.run (f x) u).1 →
      C.safe b (tree c'.program) (.prod (I.repr x) (H.repr (d.run (f x) u).1))) :
    Good C b I (((d.input c).carry).applyB c') x u := by
  obtain ⟨s,hs,hz⟩ := hd.bounded (start q) (f x) u hx ok
  change C.safe b (.seq (.pair (.atom .fst)
    (.seq (.pair (.seq (.atom .fst) (tree c.program)) (.atom .snd)) (tree d.body)))
    (tree c'.program)) (.prod (I.repr x) (encode d.tape u))
  apply C.seq
  · apply C.pair (C.free rfl)
    apply C.seq (C.pair (C.seq (C.free rfl) ?_) (C.free rfl))
    · simp only [C.out_pair,C.out_seq,C.out_fst,C.out_snd,Twin.Value.fst,Twin.Value.snd]
      rw [C.repr (p:=c) hc]
      exact C.mono ok hb
    · rw [C.out_fst]; exact hin
  · simp only [C.out_pair,C.out_seq,C.out_fst,C.out_snd,Twin.Value.fst,Twin.Value.snd]
    rw [C.repr (p:=c) hc,output L hd.paired]
    exact hout s hs hz

end WLMI.ThreadBits.Digits.JetBound
