import UElim
import UMatrix
import UNet
import Move

/-!
# Uniform translation of a network

One elimination decides regularity and provides K. On the regular
branch the results are CK, aK, b+(CK)(Xb), and (aK)(Xb).
-/
set_option autoImplicit false
open Fintype Matrix
namespace SymbolicRank.Uniform

variable {I F : Type} [Ix I] [DecidableEq I]

namespace Job

def denominator (r : Network I) (z : I → Slot) : Job (Matrix (I × Bool) (I × Bool) Slot) :=
  matrix fun i j => do
    let prod ← mul (z i.1) (r.coeff i j)
    sub (if i = j then 1 else 0) prod

def applyK (r : Network I) (z : I → Slot) (k : Matrix (I × Bool) (I × Bool) Slot) :
    Job (Network I × Slot) := do
  let c ← mm r.coeff k
  let a ← vm r.out k
  let x ← tab fun i : I × Bool => mul (z i.1) (r.inp i)
  let y ← mv c x
  let b ← vadd r.inp y
  let h ← dot a x
  return (⟨c,a,b⟩,h)

def move (r : Network I) (z : I → Slot) : Job (Option (Network I × Slot)) := do
  let d ← denominator r z
  let k ← squareInv d
  match k with
  | none => return none
  | some u =>
    let v ← applyK r z u
    return some v

end Job

def moveFee (N : ℕ) := 10^6 * (N+1)^3

namespace Translation

def prep (d : ℕ) := d * d * 24 + 2
def mm (d : ℕ) := d * d * (d * 48 + 16) + 2
def mv (d : ℕ) := d * (d * 48 + 16) + 2
def add (d : ℕ) := d * 18 + 2
def dot (d : ℕ) := d * 48 + 4
def rest (d : ℕ) := mm d + (mv d + (add d + (mv d + (add d + dot d))))

theorem cost {d M : ℕ} (hd : d ≤ 2*M) :
    prep d + (elimFee d + rest d) ≤ moveFee M := by
  unfold prep elimFee rest mm mv add dot moveFee
  have e : d^2 ≤ (2*M)^2 := Nat.pow_le_pow_left hd _
  have f : d^3 ≤ (2*M)^3 := Nat.pow_le_pow_left hd _
  ring_nf at e f ⊢
  omega

end Translation

open SymbolicRank.Move
namespace Checks
variable [Field F] [Height F] [DecidableEq F] [Fintype I]
  {r : Network I} {z : I → Slot} {p : Net I F} {x : I → F}
  {s : Tape F} {b : ℕ}

theorem denominator (hp : s.Net r p b) (hz : s.Vec z x b) :
    Checks s (Job.denominator r z) (Translation.prep (card (I × Bool))) (hPrep b)
      (fun t a => t.Mat a (blockMat (p.D x)) (hPrep b)) := by
  unfold Job.denominator
  refine mat (c := 12) ?_
  intro i j t st
  have id : t.Val (if i = j then 1 else 0) (if i = j then 1 else 0) 1 := by
    split
    · exact t.one
    · exact t.zero
  refine (mul ((hz i.1).use st) ((hp.coeff i j).use st)).bind'
    (d := 6) le_rfl (by unfold hPrep; omega) ?_
  intro u tu prod hp'
  exact (sub (id.use tu) hp').map fun _ _ _ a => a.congr (blockMat_D ..).symm

theorem xb (hp : s.Net r p b) (hz : s.Vec z x b) :
    Checks s (Job.tab fun i : I × Bool => Job.mul (z i.1) (r.inp i))
      (Translation.add (card (I × Bool))) (b+b+1)
      (fun t v => t.Vec v (entryV (X x p.b)) (b+b+1)) := by
  refine vec (c := 6) ?_
  intro i _ st
  exact (mul ((hz i.1).use st) ((hp.inp i).use st)).map
    fun _ _ _ w => w.congr (by rcases i with ⟨_,_|_⟩ <;> rfl)

theorem applyK (hp : s.Net r p b) (hz : s.Vec z x b)
    {a : Matrix (I × Bool) (I × Bool) Slot}
    (inv : s.Mat a (blockMat (p.K x)) (hElim (card (I × Bool)) (hPrep b))) :
    Checks s (Job.applyK r z a) (Translation.rest (card (I × Bool))) (hWhole (card (I × Bool)) b)
      (fun t v => t.Net v.1 (p.move x) (hWhole (card (I × Bool)) b) ∧
        t.Val v.2 (p.h x) (hWhole (card (I × Bool)) b)) := by
  let d := card (I × Bool)
  have h1 : hProd d b ≤ hWhole d b := by unfold hWhole; omega
  have h2 : hLast d b ≤ hWhole d b := by unfold hWhole; omega
  have h3 : b+b+1 ≤ hWhole d b := by unfold hWhole hPrep; omega
  have h4 : b+hLast d b+1 ≤ hWhole d b := by unfold hWhole hPrep; omega
  unfold Job.applyK
  refine (mm hp.coeff inv).bind'
    (d := Translation.mv d + (Translation.add d +
      (Translation.mv d + (Translation.add d + Translation.dot d)))) le_rfl h1 ?_
  intro t st c ck
  have k := ck.congr (movedC ..)
  refine (vm (hp.out.use st) (inv.use st)).bind'
    (d := Translation.add d + (Translation.mv d + (Translation.add d + Translation.dot d)))
    le_rfl h1 ?_
  intro u tu out ak
  have ac := ak.congr (movedA ..)
  have su := st.trans tu
  refine (xb (hp.use su) (hz.use su)).bind'
    (d := Translation.mv d + (Translation.add d + Translation.dot d)) le_rfl h3 ?_
  intro v uv w hw
  refine (mv (k.use (tu.trans uv)) hw).bind'
    (d := Translation.add d + Translation.dot d) le_rfl h2 ?_
  intro q vq y hy
  refine (vadd (hp.inp.use (su.trans (uv.trans vq))) hy).bind'
    (d := Translation.dot d) le_rfl h4 ?_
  intro l ql inp hi
  have vl := vq.trans ql
  have ul := uv.trans vl
  refine (dot (ac.use ul) (hw.use vl)).bind' (d := 0) le_rfl h2 ?_
  intro m lm val hv
  have um := ul.trans lm
  exact .done ⟨⟨(k.use (tu.trans um)).mono h1,(ac.use um).mono h1,
    ((hi.use lm).mono h4).congr (movedB ..)⟩,(hv.mono h2).congr (movedH ..)⟩

theorem move (M : ℕ) (hn : card I ≤ M) (hp : s.Net r p b) (hz : s.Vec z x b) :
    Checks s (Job.move r z) (moveFee M) (moveHeight M b) (fun t ans =>
      match ans with
      | none => ¬ p.OK x
      | some (q,h) => p.OK x ∧ t.Net q (p.move x) (moveHeight M b) ∧
        t.Val h (p.h x) (moveHeight M b)) := by
  let d := card (I × Bool)
  have hd : d ≤ 2*M := by simp only [d,card_prod,card_bool]; omega
  have hw := hBound hd b
  have h1 : hPrep b ≤ moveHeight M b := by
    apply le_trans _ hw
    unfold hWhole
    omega
  have h2 : hElim d (hPrep b) ≤ moveHeight M b := by
    apply le_trans _ hw
    unfold hWhole
    omega
  unfold Job.move
  refine (denominator hp hz).bind' (Translation.cost hd) h1 ?_
  intro t st D den
  refine (squareInv den (N := d) le_rfl).bind' (d := Translation.rest d) le_rfl h2 ?_
  rintro u tu (_|k) ans
  · exact .done fun reg => ans ((blockMat_ok _ _).mpr reg)
  · obtain ⟨yes,inv⟩ := ans
    have ok := (blockMat_ok _ _).mp yes
    have su := st.trans tu
    refine (applyK (hp.use su) (hz.use su) (inv.congr (blockMat_K ok))).bind'
      (d := 0) le_rfl hw ?_
    rintro v _ ⟨q,h⟩ ⟨a,cv⟩
    exact .done ⟨ok,a.mono hw,cv.mono hw⟩

end Checks
end SymbolicRank.Uniform
