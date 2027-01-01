import WLMI.ColorHeight.DigitLedger
import WLMI.ColorHeight.MachineCheck
import WLMI.Delay.RapidScale

/-! # The scale and remainder need no height bound at a digit boundary

Only the rounded weights and the current configuration are handed to the
digit refiner.  Signed rounding, even on arbitrary real inputs, increases the
grid exponent by at most two. The new normalization prices are a selection
from the complement array. No rank, feasibility or sampling hypothesis is
needed for the selection property.
-/
noncomputable section
namespace WLMI.ThreadBits.Digits
open History BodyHeight WeightBits Layer
open Twin (tree vec same opt)
variable {K : Type} [Field K] [DecidableEq K]
    {k q w n r t : ℕ} {s u : WeightBits.State q}

abbrev grid (n : ℕ) := vec (Fin n) (same (A:=ℝ))
abbrev labels (r n : ℕ) := vec (Fin r) (opt (same (A:=Fin n)))
abbrev natural (n : ℕ) := vec (Fin n) (same (A:=ℕ))
abbrev table (C : Machine K) (r n : ℕ) := vec (Fin r) (vec (Fin n) C.link)
abbrev side (C : Machine K) (r n : ℕ) := Twin.pair (table C r n) (labels r n)
abbrev cfg (C : Machine K) (r n : ℕ) :=
  Twin.pair (Twin.pair (Twin.pair (side C r n) (side C r n))
    (Twin.pair (Twin.pair (grid r) (grid r))
      (Twin.pair (natural r) (Twin.pair (natural r) (natural n))))) (grid n)

def start (q : ℕ) : WeightBits.State q := ⟨1,q,Nat.zero_lt_one,Nat.two_pow_pos _,le_rfl⟩

def bump (s : WeightBits.State q) (a : ℕ) : WeightBits.State q :=
  ⟨s.den,s.bound+a,s.pos,s.small.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)),
    s.base.trans (Nat.le_add_right _ _)⟩

theorem advance (s : WeightBits.State q) : Ext s 2 (bump s 4) :=
  ⟨by simp only [bump]; omega,1,4,by simp [bump]⟩

def Rows (s : WeightBits.State q) (v : Wt n) := ∀ i, RealAt s.den s.bound (v i)

section
variable {v : Wt n}

theorem Rows.zero : Rows s (0 : Wt n) := fun _ => RealAt.zero ..

theorem Rows.move (hv : Rows s v) (h : Ext s t u) : Rows u v := by
  obtain ⟨e,j,hd,he,hb⟩ := h.rescale
  intro i
  obtain ⟨x,hx,hq⟩ := hv i
  rw [hd,hb]
  exact ⟨x,hx,hq.scale he⟩

theorem Rows.more (hv : Rows s v) (j : ℕ) : Rows (bump s j) v := by
  intro i
  obtain ⟨x,hx,hq⟩ := hv i
  exact ⟨x,hx,hq.mono (Nat.le_add_right _ _)⟩

theorem Rows.array (hv : Rows s v) : RealLeaves s.den s.bound ((grid n).repr v) :=
  .array fun i => .real (hv i)

theorem Rows.ofArray (hv : RealLeaves s.den s.bound ((grid n).repr v)) : Rows s v := by
  change Args _ (.array fun i => .real (v i)) at hv
  cases hv with
  | array ha => exact fun i => (ha i).weight (RealAt.zero ..)

theorem Rows.priced (hv : Rows s v) (hs : s.bound ≤ k) :
    Args (Priced k) ((grid n).repr v) := by
  apply Args.array
  intro i
  apply Args.real
  change costReal (v i) ≤ 2^k
  obtain ⟨x,hx,hq⟩ := hv i
  rw [hx]
  exact price_cast ((hq.height s.pos s.small).mono hs)

theorem Rows.leading {p : Prices n} (h : Rows s p.1) (M : ℝ) :
    Rows (bump s 2) (newWeights M p).1 := by
  intro i
  apply (h i |>.add (h i)).add
  unfold Layer.sign
  split
  · exact (RealAt.zero ..).sub (RealAt.one s.small)
  · exact RealAt.one (s.small.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))

theorem Rows.twice (hv : Rows s v) : Rows (bump s 4) (Layer.double v) :=
  Rows.more (s:=bump s 1) (v:=Layer.double v) (fun i => (hv i).add (hv i)) 3

theorem Rows.residual {z : Wt n} (hv : Rows s v) (hz : Rows (bump s 2) z) :
    Rows (bump s 4) (Layer.complement z v) := by
  have hd : Rows (bump s 1) (Layer.double v) := fun i => (hv i).add (hv i)
  exact fun i => (hz.more 1 i).sub (hd.more 2 i)

end

structure Cfg (s : WeightBits.State q) (v : Config K r n) : Prop where
  left : Rows s v.X
  right : Rows s v.Y
  dual : Rows s v.2

structure Active (s : WeightBits.State q) (z : Stage K r n) : Prop where
  amount : Rows s z.2.1.1
  current : Cfg s z.2.2

omit [Field K] [DecidableEq K] in
theorem seed (x : Signed K r n) (s : WeightBits.State q) :
    Active s (x.1,((0:Wt n),x.2.2.2),origin x.2.1 x.2.2.1) :=
  ⟨Rows.zero,Rows.zero,Rows.zero,Rows.zero⟩

theorem selected (P : MM.Square) (hr : 0 < r) (hn : r ≤ n) (A : Tab K r n)
    {z : Wt n} (hz : Rows s z) : Rows s (((Layer.method P hr hn).out A z).2) := by
  unfold Layer.method Normalize.build
  simp only
  generalize MM.chunks hr hn = h
  cases h
  intro i
  exact hz _

theorem raise (P : MM.Square) (hr : 0 < r) (hn : r ≤ n)
    {x : Stage K r n} (hx : Active s x) :
    Active (bump s 4) (x.1,newWeights x.1 x.2.1,
      beginDigit (Layer.method P hr hn) (newWeights x.1 x.2.1).1 x.2.2) := by
  have hw := hx.amount.leading x.1
  exact ⟨hw.more 2,hx.current.left.twice,
    selected P hr hn x.2.2.tab.2.1 (hx.current.dual.residual hw),hx.current.dual.twice⟩

end WLMI.ThreadBits.Digits
