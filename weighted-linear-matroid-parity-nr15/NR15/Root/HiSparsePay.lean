import NR15.Root.HiAges
import NR15.Root.HiPayRain

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill NR53.Phys.Bands
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : I → X} {T : I → ℝ} {N H : I → ℕ}
  {V : I → Cabinet F} {A B : I → Replace.Packet F}
  {R : I → Mem ℕ} {G : I → Grid F}

open NR53.Phys.Reader.Collect.Balance
variable {Z : I → Mem (Pile F)} {Y : I → Mem ℤ} {P : I → ℕ}

structure Supply (T : I → ℝ) (N H : I → ℕ) (B : I → Replace.Packet F)
    (Z : I → Mem (Pile F)) (P : I → ℕ) : Prop extends Volume T N H B where
  trace : ∀ i, (N i:ℝ) * logFactor (P i) ≤ T i
  small : ∀ i k, k < N i → logFactor ((Z i k).2.1) ≤ logFactor (P i)

namespace Supply
variable (w : Supply T N H B Z P)
include w

theorem pay_signal (n : Paid F x N T) (z : Paid F x Z T) (y : Paid F x Y T) :
    Paid F x (fun i => signals (N i) (Z i) (Y i)) T := by
  apply (n.pair (z.pair y)).seq
  refine Paid.tabulate (n:=N) (f:=fun i j => probe (Z i j) (Y i j)) w.budget
    (U:=fun i => logFactor (P i)) (Budget.of_nat (fun i => logFactor_pos _))
    1 (by simpa using w.trace) Paid.input.fst ((Fixed.lit 0).paid _ w.budget) ?_
  have c := Fixed.var (F:=F) (X:=(Mem (Pile F) × Mem ℤ) × ℕ)
  have m : Budget (fun j : Tick N => (logFactor (P j.1):ℝ)) :=
    Budget.of_nat (fun _ => logFactor_pos _)
  have f := ((c.fst.fst.get c.snd).pair (c.fst.snd.get c.snd)).paid
    (fun j : Tick N => ((Z j.1,Y j.1),j.2.val)) m
  exact ((Paid.input.fst.snd.pair Paid.input.snd).seq f).seq
    ((paid_probe _).mono (fun j => Nat.cast_le.mpr (w.small j.1 _ j.2.isLt)))

variable (n : Paid F x N T) (v : Paid F x V T) (a : Paid F x A T) (b : Paid F x B T)
include n v a b

theorem pay_ages (d : ℕ) :
    Paid F x (fun i => ages (N i) (V i) (A i) (B i) d) T := by
  induction d with
  | zero => exact (Fixed.int 0).empty.paid _ w.budget
  | succ d ih =>
    have u := pay_pointer w.budget n v b w.span w.pile d
    have k : Fixed F (fun r : (ℕ × Replace.Packet F × Cabinet F × Mem ℕ × Mem ℤ) × ℕ =>
        stepAge r.1.2.1 r.1.2.2.1 d r.1.2.2.2.1 r.1.2.2.2.2 r.2) := by
      dsimp only [stepAge,Level.label,Level.depth]
      circuit
    exact (n.pair (a.pair (v.pair (u.pair ih)))).seq
      (Fixed.left.payTab (.int 0) k _ w.budget w.span)

variable (z : Paid F x Z T)
include z

theorem pay_sparse_column (d : ℕ) :
    Paid F x (fun i => sparseColumn (N i) (V i) (A i) (B i) (Z i) d) T := by
  have p := pay_pointer w.budget n v b w.span w.pile d
  have u := w.pay_signal n z (w.pay_ages n v a b d)
  have t := w.pay_signal n z (w.pay_ages n v a b (d+1))
  have k : Fixed F
      (fun r : (ℕ × Cabinet F × Replace.Packet F × Mem ℕ × Mem F × Mem F) × ℕ =>
        readPair r.1.2.1 r.1.2.2.1 r.1.2.2.2.1 d r.1.2.2.2.2.1 r.1.2.2.2.2.2 r.2) := by
    dsimp only [readPair,deltaPair,named,Level.label,Level.depth]
    circuit
  exact (n.pair (v.pair (a.pair (p.pair (u.pair t))))).seq
    (Fixed.left.payTab ((Fixed.num 0).pair (.lit 0)) k _ w.budget w.span)

variable (h : Paid F x H T) (g : Paid F x G T)
include h g

theorem pay_sparse_up (d : ℕ) :
    Paid F x (fun i => sparseUp (N i) (H i) (V i) (A i) (B i) (Z i) (G i) d) T := by
  induction d with
  | zero => exact g
  | succ d ih => exact w.paint_paid n h ih (w.pay_sparse_column n v a b z d)

theorem pay_sparse {C : I → Mem F} (c : Paid F x C T) :
    Paid F x (fun i => sparseShade (N i) (H i) (V i) (A i) (B i) (Z i) (G i) (C i)) T :=
  w.final_paid n h (w.pay_down n h v b (w.pay_sparse_up n v a b z h g 6) 6) c

end Supply
end Logbook
end NR15.Root.High
