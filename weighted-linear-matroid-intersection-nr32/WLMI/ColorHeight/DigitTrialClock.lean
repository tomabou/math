import WLMI.ColorHeight.DigitClock

/-! # Timing of the shared-tape signed-digit program -/
noncomputable section
namespace WLMI.ThreadBits.Digits
open History Height Height.Flow Model LV Layer
open Twin (tree Link)
variable {K X Y Z : Type} [Field K] [DecidableEq K] {C : Machine K}
    {k n r l N a t i j b : ℕ} {I : Link X X} {J : Link Y Y}
    {p : Trial K N l X Y} {f : Trial K N l Y Z} {x : X} {ξ : Bits N l}
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

structure Paid (C : Machine K) (k t : ℕ) (I : Link X X) (p : Trial K N l X Y)
    (x : X) (ξ : Bits N l) : Prop where
  check : C.safe k (tree p) ((Twin.pair I (bits N l)).repr (x,ξ))
  time : (p.run (x,ξ)).2 ≤ t

theorem Paid.more (h : Paid C k t I p x ξ) (hb : t ≤ b) : Paid C k b I p x ξ :=
  ⟨h.check,h.time.trans hb⟩

theorem Paid.chain (L : Laws C) (hp : Twin.Program C.link (Twin.pair I (bits N l)) J p p)
    (h : Paid C k t I p x ξ) (hf : Paid C k b J f (p.run (x,ξ)).1 ξ) :
    Paid C k (t+b+2) I (LV.chain p f) x ξ := by
  constructor
  · apply C.seq (C.pair h.check (C.free rfl))
    erw [C.out_pair,L.run hp,C.out_snd]
    exact hf.check
  · simp only [LV.chain,Cmd.run,addCost,Atom.ticks]
    have := h.time
    have := hf.time
    omega

theorem Paid.input (L : Laws C) {g : X → Y} (c : Build K g a) (x : X)
    (hc : Twin.Program C.link I J c.program c.program)
    (hs : C.safe k (tree c.program) (I.repr x))
    (hf : Paid C k t J f (g x) ξ) :
    Paid C k (1+a+t+2) I (LV.chain (pureCmd c.program) f) x ξ := by
  apply Paid.chain L (Twin.Proofs.WLMI.LV.pureCmd C.link I J _ _ hc)
  · constructor
    · apply C.seq (C.free rfl)
      erw [C.out_fst]
      exact hs
    · exact Nat.add_le_add_left (c.spec x).2 _
  · simp only [pureCmd,Cmd.run,addCost,(c.spec x).1]
    exact hf

theorem paid_digit
    (g : Cmd K (Rapid.Raw K r n N l) (Config K r n)) (x : Stage K r n)
    (hs : C.safe k (tree g) ((raw C r n N l).repr ((x.2.1.1,ξ),x.2.2)))
    (ht : (g.run ((x.2.1.1,ξ),x.2.2)).2 ≤ t) :
    Paid C k (60+t) (stage C r n) (Rapid.digitCmd g) x ξ := by
  constructor
  · apply C.pair (C.free rfl)
    apply C.pair (C.free rfl)
    apply C.seq (C.free rfl)
    have he := C.repr (p:=Rapid.toRaw (K:=K)) (Twin.Proofs.WLMI.Rapid.toRaw C.link) (x,ξ)
    erw [he]
    exact hs
  · have he := (Rapid.toRaw (K:=K)).spec (x,ξ)
    simp only [Rapid.digitCmd,Cmd.run,Atom.ticks,addCost,he.1]
    have := he.2
    omega

end WLMI.ThreadBits.Digits
