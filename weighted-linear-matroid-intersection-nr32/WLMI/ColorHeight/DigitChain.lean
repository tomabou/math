import WLMI.ColorHeight.DigitPull
import WLMI.ColorHeight.DigitConfig

/-! # A paid invariant for a trial sharing a read-only random tape -/
noncomputable section
namespace WLMI.ThreadBits.Digits
open History BodyHeight Model LV
open Twin (tree vec same Link)
open WeightBits (Ext)
variable {K X Y Z : Type} [Field K] [DecidableEq K] {C : Machine K}
    {k q w n r N l t : ℕ} {s : WeightBits.State q}

abbrev Inv (q : ℕ) (X : Type) := WeightBits.State q → X → Prop

structure TrialBound (C : Machine K) (k q w : ℕ)
    (I : Link X X) (J : Link Y Y) (A : Inv q X) (B : Inv q Y) (p : Trial K N l X Y) : Prop where
  paired : Twin.Program C.link (Twin.pair I (bits N l)) J p p
  bounded : ∀ (s : WeightBits.State q) (x : X) (b : Bits N l),
    A s x → C.safe k (tree p) ((Twin.pair I (bits N l)).repr (x,b)) →
    ∃ u : WeightBits.State q, Ext s (w * (p.run (x,b)).2) u ∧ B u (p.run (x,b)).1

namespace TrialBound

variable {I : Link X X} {J : Link Y Y} {H : Link Z Z}
  {A : Inv q X} {B : Inv q Y} {F : Inv q Z}
  {p : Trial K N l X Y} {d : Trial K N l Y Z}

theorem split (L : Laws C) (P : Pull C)
    (hp : Twin.Program C.link (Twin.pair I (bits N l)) J p p)
    (x : X) (b : Bits N l)
    (ok : C.safe k (tree (LV.chain p d)) ((Twin.pair I (bits N l)).repr (x,b))) :
    C.safe k (tree p) ((Twin.pair I (bits N l)).repr (x,b)) ∧
    C.safe k (tree d) ((Twin.pair J (bits N l)).repr ((p.run (x,b)).1,b)) := by
  change C.safe k (.seq (.pair (tree p) (.atom .snd)) (tree d)) _ at ok
  obtain ⟨ha,hb⟩ := P.seq ok
  rw [C.out_pair,L.run hp,C.out_snd] at hb
  exact ⟨(P.pair ha).1,hb⟩

theorem chain (L : Laws C) (P : Pull C)
    (hp : TrialBound C k q w I J A B p) (hd : TrialBound C k q w J H B F d) :
    TrialBound C k q w I H A F (LV.chain p d) := by
  refine ⟨Twin.Proofs.WLMI.LV.chain C.link I J H p p hp.paired d d hd.paired,?_⟩
  intro s x b hx ok
  obtain ⟨a,e⟩ := split (d:=d) L P hp.paired x b ok
  obtain ⟨u,hu,hy⟩ := hp.bounded s x b hx a
  obtain ⟨v,hv,hz⟩ := hd.bounded u _ b hy e
  simp only [LV.chain,Cmd.run,Atom.ticks,addCost]
  refine ⟨v,(hu.trans hv).more ?_,hz⟩
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  omega

theorem prepare (L : Laws C) (P : Pull C) (D : Ledger C k q w)
    {f : X → Y} (p : Build K f t) (hp : Twin.Program C.link I J p.program p.program)
    (hf : ∀ s x, A s x → ∃ u, Ext s 2 u ∧ B u (f x))
    (hd : TrialBound C k q w J H B F d) :
    TrialBound C k q w I H A F (LV.chain (pureCmd p.program) d) := by
  have h₀ := Twin.Proofs.WLMI.LV.pureCmd (N:=N) (l:=l) C.link I J p.program p.program hp
  refine ⟨Twin.Proofs.WLMI.LV.chain C.link I J H _ _ h₀ d d hd.paired,?_⟩
  intro s x b hx ok
  obtain ⟨u,hu,hy⟩ := hf s x hx
  have he := (split (d:=d) L P h₀ x b ok).2
  simp only [pureCmd,Cmd.run,Atom.ticks,addCost,(p.spec x).1] at he
  obtain ⟨v,hv,hz⟩ := hd.bounded u (f x) b hy he
  simp only [LV.chain,pureCmd,Cmd.run,Atom.ticks,addCost,(p.spec x).1]
  refine ⟨v,(hu.trans hv).more ?_,hz⟩
  rw [Nat.mul_add]
  apply Nat.add_le_add_right
  exact le_trans (by omega : 2 ≤ 1+(p.program.run x).2+1+1) (Nat.le_mul_of_pos_left _ D.speed)

end TrialBound
end WLMI.ThreadBits.Digits
