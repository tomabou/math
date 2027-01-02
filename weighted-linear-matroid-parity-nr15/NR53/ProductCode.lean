import NR53.Product
import Mathlib.Tactic.Positivity

/-! Compilation of the linear forms, input arrays and output accumulator.
Dimensions are part of the job. The constants of the compiled program
depend only on the fixed formula. -/
set_option autoImplicit false
namespace NR53.Formula
variable {F X : Type} [Field F] [DecidableEq F] {q h R : ℕ} (f : Formula F q h R)

theorem scalar_fixed : Fixed F (scalar (F := F)) := by
  have x := Fixed.var (F := F) (X := Job F)
  have z := Fixed.lit (F := F) (X := Job F) 0
  have i := Fixed.num (F := F) (X := Job F) 0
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

def childBound (q h C : ℕ) (x : Job F) :=
  C * ((x.1.1 / q)+1) * ((x.1.2 / h)+1)

def joinBound (C : ℕ) (x : Job F) := C * (x.1.1+1) * (x.1.1+1)

theorem child_code :
    ∃ C, Computes F f.child (fun t => childBound q h C t.1) := by
  have t := Fixed.var (F := F) (X := Job F × ℕ)
  have n := t.fst.fst.fst.quot (.num q)
  have b := t.fst.fst.snd.quot (.num h)
  obtain ⟨d,hd⟩ := n.pair b
  obtain ⟨a,ha⟩ := linear_array f.left n b t.snd t.fst.snd.fst
  obtain ⟨c,hc⟩ := linear_array f.right b n t.snd t.fst.snd.snd
  refine ⟨d+a+c,(hd.pair (ha.pair hc)).mono ?_⟩
  intro y
  unfold childBound
  ring_nf
  omega

theorem join_code :
    ∃ C, Computes F f.accumulate (fun t => joinBound C t.1.1.1) := by
  let Z := ((Job F × ℕ) × Grid F) × Grid F
  let N := fun x : Z => x.1.1.1.1.1
  let g := fun u : (Z × ℕ) × ℕ =>
    let n := N u.1.1 / q
    u.1.1.1.2 u.1.2 u.2 + u.1.1.2 (u.1.2%n) (u.2%n) *
      f.output u.1.1.1.1.2 (u.1.2/n) (u.2/n)
  have t := Fixed.var (F := F) (X := Z)
  have hN : Fixed F N := t.fst.fst.fst.fst.fst
  apply Fixed.rectangle hN hN (f := g)
  have u := Fixed.var (F := F) (X := (Z × ℕ) × ℕ)
  have x := u.fst.fst
  have n := (x.seq hN).quot (.num q)
  have i := u.fst.snd
  have j := u.snd
  have old := (x.fst.snd.get i).get j
  have part := (x.snd.get (i.rem n)).get (j.rem n)
  have coeffs := f.output_fixed x.fst.fst.snd (i.quot n) (j.quot n)
  exact old.add (part.mul coeffs)

theorem compiled (hq : 0 < q) (hh : 0 < h) (slim : h ≤ q) :
    ∃ H K : ℕ, ComputesOn F
      (fun z : Job F × ℕ => valid q h z.2 z.1)
      (fun z => f.program.eval z.2 z.1)
      (fun z => Recipe.time R H (fun d => K*(q^d)^2) z.2) := by
  obtain ⟨a,ha⟩ := f.child_code
  obtain ⟨b,hb⟩ := f.join_code
  let K := 4*a + b*(q+1)^2
  have hbound : ∀ d (x : Job F), valid q h (d+1) x →
      childBound q h a x + joinBound b x ≤ K*(q^d)^2 := by
    intro d x hx
    obtain ⟨en,eb⟩ := sizes hq hh hx
    unfold childBound joinBound
    rw [en,eb,hx.1,pow_succ]
    have pos : 1 ≤ q^d := pow_pos hq _
    have le := Nat.pow_le_pow_left slim d
    calc
      _ ≤ a*(2*q^d)*(2*q^d) + b*((q+1)*q^d)*((q+1)*q^d) := by
        have h1 : q^d + 1 ≤ 2*q^d := by omega
        have h2 : h^d + 1 ≤ 2*q^d := by omega
        have h3 : q^d*q+1 ≤ (q+1)*q^d := by
          rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm q]
          omega
        gcongr
      _ = K*(q^d)^2 := by unfold K; ring
  obtain ⟨H,hH⟩ := f.program.implement (F := F) (valid q h)
    scalar_fixed (Fixed.lit (X := Job F) 0).empty.empty
    (u := childBound q h a) (v := joinBound b) ha hb
    (fun d => K*(q^d)^2) hbound (fun d x hx i _ => f.valid_child hq hh d x hx i)
  exact ⟨H,K,hH⟩

end NR53.Formula
