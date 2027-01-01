import WLMI.ColorHeight.DigitChain
import WLMI.ColorHeight.RankSources

/-! # The actual shared-tape signed-digit command

For every field, every pair of input arrays, every scale and real weight
array, and every random tape, each completed allDigits run satisfying
the local charge condition has small final prices.  The proof does not
assume the output or any intermediate result is mathematically correct.
-/
noncomputable section
namespace WLMI.ThreadBits.Digits
open History BodyHeight Model LV Layer
open Twin (tree vec same Link)
open WeightBits (Ext)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {k q w n r N l t h a : ℕ} {s : WeightBits.State q}

set_option maxHeartbeats 900000
set_option maxRecDepth 8192

theorem digit (B : Pull C) (D : Ledger C k q w)
    (f : Cmd K (Rapid.Raw K r n N l) (Config K r n))
    (hf : Twin.Program C.link (raw C r n N l) (cfg C r n) f f) :
    TrialBound C k q w (stage C r n) (stage C r n) Active Active (Rapid.digitCmd f) := by
  refine ⟨Twin.Proofs.WLMI.Rapid.digitCmd C.link f f hf,?_⟩
  intro s x b hx ok
  have ht := B.after (c:=Rapid.toRaw (K:=K) (n:=n) (r:=r) (N:=N) (l:=l)) (r:=tree f)
    (Twin.Proofs.WLMI.Rapid.toRaw C.link) (x,b) (B.pair (B.pair ok).2).2
  obtain ⟨u,hu,hv⟩ := D.run hf ((x.2.1.1,b),x.2.2) s ht (hx.raw_input D b)
  have he := (Rapid.toRaw (K:=K)).spec (x,b)
  simp only [Rapid.digitCmd,Cmd.run,Atom.ticks,addCost,he.1]
  refine ⟨u,hu.more ?_,hx.amount.move hu,Cfg.ofLeaves hv⟩
  apply Nat.mul_le_mul_left
  omega

def AnyInput (_ : WeightBits.State q) (_ : Signed K r n) : Prop := True

theorem all (L : Laws C) (B : Pull C) (D : Ledger C k q w)
    (J : Rapid.Kit K r n N h a l) (eJ : Twin.Records.WLMI.Rapid.Kit C.link J J)
    (M : MM.Shapes) (P : MM.Square) (hr : 0 < r) (hn : r ≤ n) (j : ℕ) :
    TrialBound C k q w (signed C r n) (stage C r n) AnyInput Active
      (Rapid.allDigits J M (Layer.method P hr hn) j) := by
  have hd := digit B D (Rapid.refineCode J M) (Twin.Proofs.WLMI.Rapid.refineCode C.link J J eJ M)
  induction j with
  | zero =>
    exact TrialBound.prepare L B D seedCode (Twin.Proofs.WLMI.Layer.seedCode C.link)
      (fun s x _ => ⟨s,(Ext.refl s).more (by decide),seed x s⟩) hd
  | succ j ih =>
    exact TrialBound.chain L B ih (TrialBound.prepare L B D (raisedCode (Layer.method P hr hn))
      (Twin.Proofs.WLMI.Layer.raisedCode C.link _ _
        (Twin.Proofs.WLMI.Layer.method C.link P hr hn))
      (fun s x hx => ⟨_,advance s,raise P hr hn hx⟩) hd)

def cost (q w t : ℕ) := q + w*t*(q+2)

theorem cost_mono {a b : ℕ} (h : a ≤ b) : cost q w a ≤ cost q w b := by
  unfold cost; gcongr

theorem ledger_price {v : Wt n} {b : ℕ} (h : Ext (start q) (w*t) s) (hv : Rows s v)
    (hb : cost q w t ≤ b) : Args (Priced b) ((grid n).repr v) :=
  hv.priced (h.growth.trans hb)

theorem rapid_price (L : Laws C) (B : Pull C) (D : Ledger C k q w)
    (J : Rapid.Kit K r n N h a l) (eJ : Twin.Records.WLMI.Rapid.Kit C.link J J)
    (M : MM.Shapes) (P : MM.Square) (hr : 0 < r) (hn : r ≤ n) (j : ℕ)
    (x : Signed K r n) (b : Bits N l)
    (ok : C.safe k (tree (Rapid.allDigits J M (Layer.method P hr hn) j))
      ((Twin.pair (signed C r n) (bits N l)).repr (x,b))) :
    let y := (Rapid.allDigits J M (Layer.method P hr hn) j).run (x,b)
    Args (Priced (cost q w y.2)) ((grid r).repr y.1.2.2.Y) := by
  obtain ⟨s,hx,hy⟩ := (all L B D J eJ M P hr hn j).bounded (start q) x b trivial ok
  exact ledger_price hx hy.current.right le_rfl

end WLMI.ThreadBits.Digits
