import NR15.Matrix.Product
import Mathlib.Tactic.Positivity

/-! Compilation of the linear forms, input arrays and output accumulator.
Dimensions are part of the job. The constants of the compiled program
depend only on the fixed formula. -/
set_option autoImplicit false
namespace NR15.Rect.TensorRule
open NR53
variable {F X : Type} [Field F] [DecidableEq F] {q h w R : ℕ} (f : TensorRule F q h w R)

theorem scalar_fixed : Fixed F (scalar (F := F)) := by
  have x := Fixed.var (F := F) (X := Packet F)
  have z := Fixed.lit (F := F) (X := Packet F) 0
  have i := Fixed.num (F := F) (X := Packet F) 0
  have a := (x.snd.fst.get i).get i
  have b := (x.snd.snd.get i).get i
  exact z.empty.empty.put i (z.empty.put i (a.mul b))

theorem linear_array (c : Fin R → Pos q h → F)
    {n b l : X → ℕ} {A : X → Grid F}
    (hn : Fixed F n) (hb : Fixed F b) (hl : Fixed F l) (hA : Fixed F A) :
    ∃ C : ℕ, Computes F
      (fun x => rectangle (n x) (b x) (fun i j => linear (coeff c (l x))
        (fun t => A x (i+n x*t.1.val) (j+b x*t.2.val))))
      (fun x => C * (n x + 1) * (b x + 1)) := by
  let g := fun (t : (X × ℕ) × ℕ) (u : Pos q h) =>
    A t.1.1 (t.1.2 + n t.1.1*u.1.val) (t.2 + b t.1.1*u.2.val)
  let k := fun t : (X × ℕ) × ℕ => linear (coeff c (l t.1.1)) (g t)
  apply Fixed.rectangle hn hb (f := k)
  have t := Fixed.var (F := F) (X := (X × ℕ) × ℕ)
  have x := t.fst.fst
  apply linear_fixed c (x.seq hl) (g := g)
  intro u
  have i := t.fst.snd.inc ((x.seq hn).times (.num u.1.val))
  have j := t.snd.inc ((x.seq hb).times (.num u.2.val))
  exact ((x.seq hA).get i).get j

def childFee (q h w C : ℕ) (x : Packet F) :=
  C * ((x.1.1 / q)+1) * ((x.1.2.1 / h)+1) +
  C * ((x.1.2.1 / h)+1) * ((x.1.2.2 / w)+1)

def joinFee (C : ℕ) (x : Packet F) := C * (x.1.1+1) * (x.1.2.2+1)

theorem child_code :
    ∃ C, Computes F f.child (fun t => childFee q h w C t.1) := by
  have t := Fixed.var (F := F) (X := Packet F × ℕ)
  have n := t.fst.fst.fst.quot (.num q)
  have b := t.fst.fst.snd.fst.quot (.num h)
  have m := t.fst.fst.snd.snd.quot (.num w)
  obtain ⟨d,hd⟩ := n.pair (b.pair m)
  obtain ⟨a,ha⟩ := linear_array f.left n b t.snd t.fst.snd.fst
  obtain ⟨c,hc⟩ := linear_array f.right b m t.snd t.fst.snd.snd
  refine ⟨d+a+c,(hd.pair (ha.pair hc)).mono ?_⟩
  intro y
  unfold childFee
  ring_nf
  omega

theorem join_code :
    ∃ C, Computes F f.accumulate (fun t => joinFee C t.1.1.1) := by
  let Z := ((Packet F × ℕ) × Grid F) × Grid F
  let N := fun x : Z => x.1.1.1.1.1
  let M := fun x : Z => x.1.1.1.1.2.2
  let g := fun u : (Z × ℕ) × ℕ =>
    let n := N u.1.1 / q
    let m := M u.1.1 / w
    u.1.1.1.2 u.1.2 u.2 + u.1.1.2 (u.1.2%n) (u.2%m) *
      f.output u.1.1.1.1.2 (u.1.2/n) (u.2/m)
  have t := Fixed.var (F := F) (X := Z)
  have hN : Fixed F N := t.fst.fst.fst.fst.fst
  have hM : Fixed F M := t.fst.fst.fst.fst.snd.snd
  apply Fixed.rectangle hN hM (f := g)
  have u := Fixed.var (F := F) (X := (Z × ℕ) × ℕ)
  have x := u.fst.fst
  have n := (x.seq hN).quot (.num q)
  have m := (x.seq hM).quot (.num w)
  have i := u.fst.snd
  have j := u.snd
  have old := (x.fst.snd.get i).get j
  have part := (x.snd.get (i.rem n)).get (j.rem m)
  have coeffs := f.output_fixed x.fst.fst.snd (i.quot n) (j.quot m)
  exact old.add (part.mul coeffs)

private theorem fee_le {a b B : ℕ} (ha : 0 < a) (hb : 0 < b)
    (fit : a*b ≤ B) (C d : ℕ) :
    C*(a^d+1)*(b^d+1) ≤ 4*C*B^d := by
  have pa : 0 < a^d := pow_pos ha _
  have pb : 0 < b^d := pow_pos hb _
  calc
    _ ≤ C*(2*a^d)*(2*b^d) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left C (by omega)) (by omega)
    _ = 4*C*(a*b)^d := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fit _)

theorem compiled (hq : 0 < q) (hh : 0 < h) (hw : 0 < w)
    {B : ℕ} (qh : q*h ≤ B) (hw' : h*w ≤ B) (qw : q*w ≤ B) :
    ∃ H K : ℕ, ComputesOn F
      (fun z : Packet F × ℕ => valid q h w z.2 z.1)
      (fun z => f.program.eval z.2 z.1)
      (fun z => Recipe.time R H (fun d => K*B^d) z.2) := by
  obtain ⟨a,ha⟩ := f.child_code
  obtain ⟨b,hb⟩ := f.join_code
  let K := 8*a + 4*b*B
  have hbound : ∀ d (x : Packet F), valid q h w (d+1) x →
      childFee q h w a x + joinFee b x ≤ K*B^d := by
    intro d x hx
    obtain ⟨en,eb,em⟩ := sizes hq hh hw hx
    unfold childFee joinFee
    rw [en,eb,em,hx.1,hx.2.2]
    refine (Nat.add_le_add (Nat.add_le_add (fee_le hq hh qh a d) (fee_le hh hw hw' a d))
      (fee_le hq hw qw b (d+1))).trans_eq ?_
    unfold K
    rw [pow_succ]
    ring
  obtain ⟨H,hH⟩ := f.program.implement (F := F) (valid q h w)
    scalar_fixed (Fixed.lit (X := Packet F) 0).empty.empty
    (u := childFee q h w a) (v := joinFee b) ha hb
    (fun d => K*B^d) hbound (fun d x hx i _ => f.valid_child hq hh hw d x hx i)
  exact ⟨H,K,hH⟩
end NR15.Rect.TensorRule
